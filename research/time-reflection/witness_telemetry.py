"""Replay witness-filter gain and error bounds from aggregate block moments."""
from dataclasses import dataclass
from math import inf, isfinite, sqrt
from pathlib import Path
import json


@dataclass(frozen=True)
class Moments:
    n: int
    yy: float
    xx: float
    xy: float

    def __post_init__(self):
        if self.n <= 0 or self.yy <= 0 or self.xx < 0:
            raise ValueError('invalid moments')
        if not all(map(isfinite, (self.yy, self.xx, self.xy))):
            raise ValueError('nonfinite moments')
        if self.xy**2 > self.yy*self.xx*(1+1e-12):
            raise ValueError('inconsistent cross moment')

    @classmethod
    def from_record(cls, record):
        return cls(*(record[k] for k in ('n','yy','xx','xy')))

    def ratio_squared(self, g):
        return max(0., (self.yy - 2*g*self.xy + g*g*self.xx)/self.yy)

    def ratio(self, g):
        return sqrt(self.ratio_squared(g))

    def safe_upper(self):
        """Nonnegative gains with empirical background MSE no worse than raw."""
        return max(0., 2*self.xy/self.xx) if self.xx else inf


def constrained_gain(s, leak, loss):
    if not all(isfinite(x) and x >= 0 for x in (leak, loss)):
        raise ValueError('invalid leakage or loss budget')
    cap = loss/leak if leak else inf
    return min(cap, max(0., s.xy/s.xx)) if s.xx else 0.


def minimax_gain(groups, cap):
    """Minimize the maximum of finitely many relative MSE quadratics."""
    if not groups or not isfinite(cap) or cap < 0:
        raise ValueError('invalid minimax domain')
    candidates = [0., cap]
    for i, a in enumerate(groups):
        if a.xx:
            candidates.append(a.xy/a.xx)
        for b in groups[:i]:
            den = a.xx/a.yy - b.xx/b.yy
            if den:
                candidates.append(2*(a.xy/a.yy-b.xy/b.yy)/den)
    return min((g for g in candidates if 0 <= g <= cap),
               key=lambda g: (max(s.ratio_squared(g) for s in groups), g))


def worst_variable_leak_ratio(s, gain, amplitude, leak, mean_abs):
    """Exact empirical worst RMS when each block may have independent leakage sign."""
    if not all(isfinite(x) and x >= 0 for x in (amplitude, leak, mean_abs)):
        raise ValueError('invalid error premise')
    r = s.ratio(gain)
    residual_mse = r*r*s.yy/s.n
    if mean_abs**2 > residual_mse*(1+1e-12):
        raise ValueError('inconsistent absolute moment')
    b = abs(gain)*amplitude*leak
    return sqrt((residual_mse+2*b*mean_abs+b*b)/(s.yy/s.n))


def main():
    data = json.loads(Path(__file__).with_name('witness-telemetry-stats.json').read_text())
    p = data['protocol']
    train = Moments.from_record(data['training'])
    days = {day: Moments.from_record(s) for day, s in data['days'].items()}
    training = [s for day,s in days.items() if day <= p['trainingThrough']]
    cap = p['lossBudget']/p['leakBound']
    gains = {'full': constrained_gain(train, 0, 0),
             'capped': constrained_gain(train, p['leakBound'], p['lossBudget']),
             'minimax': minimax_gain(training, cap)}
    for name,g in gains.items():
        assert abs(g-data['gain'][name]) < 1e-12
    assert abs(min(cap, *(s.safe_upper() for s in training))-data['robustCap']) < 1e-12
    for lag,row in data['stress'].items():
        s = Moments.from_record(row)
        for name,g in gains.items():
            assert abs(s.ratio(g)-row['ratios'][name]) < 1e-12
        print('lag',lag,'blocks',s.n,'safe_gain_upper',s.safe_upper(),
              'ratios',{k:round(s.ratio(v),6) for k,v in gains.items()})
    for name,g in gains.items():
        s = Moments.from_record(data['stress']['0'])
        row = data['variableLeak'][name]
        ratio = worst_variable_leak_ratio(s,g,p['injectedAmplitude'],p['leakBound'],
                                          row['mean_abs_residual'])
        assert abs(ratio-row['worst_independent_sign_ratio']) < 1e-12
    print('AGGREGATE_REPLAY_PASS')


if __name__ == '__main__':
    main()
