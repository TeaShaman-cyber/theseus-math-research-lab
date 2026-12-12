"""Conditional nonworsening guards evaluated on chronological calibration batches."""
from math import isfinite, sqrt
from pathlib import Path
import json

from witness_telemetry import Moments


def validate_cap(cap):
    if not isfinite(cap) or cap < 0:
        raise ValueError('invalid gain cap')


def rectangle_gain(regimes, cap):
    validate_cap(cap)
    if not regimes:
        return 0.
    lo = min(s.xy/s.n for s in regimes)
    hi = max(s.xx/s.n for s in regimes)
    return min(cap, max(0., lo/hi)) if hi else 0.


def ratio_lower(regimes):
    informative = [s.xy/s.xx for s in regimes if s.xx > 0]
    return min(informative) if informative else 0.


def ratio_gain(regimes, cap):
    validate_cap(cap)
    return min(cap, max(0., ratio_lower(regimes)))


def evaluate(batches, cap):
    validate_cap(cap)
    names = ('raw', 'fixed', 'local', 'guard', 'ratio_guard')
    sums = {name: dict(error=0., worse=0, active=0, gains=[])
            for name in names}
    total = 0.
    rect_premise = 0
    ratio_premise = 0
    for b in batches:
        cal, test = b['cal'], b['test']
        xx = sum(s.xx for s in cal)
        local = min(cap, max(0., sum(s.xy for s in cal)/xx)) if xx else 0.
        gs = dict(raw=0., fixed=cap, local=local,
                  guard=rectangle_gain(cal, cap),
                  ratio_guard=ratio_gain(cal, cap))
        total += test.yy
        rect_premise += (test.xy/test.n >= min(s.xy/s.n for s in cal)
                         and test.xx/test.n <= max(s.xx/s.n for s in cal))
        ratio_premise += test.xy >= ratio_lower(cal)*test.xx
        for name,g in gs.items():
            row = sums[name]
            err = test.yy*test.ratio_squared(g)
            row['error'] += err
            row['worse'] += err > test.yy+1e-12
            row['active'] += g > 0
            row['gains'].append(g)
    if not total:
        raise ValueError('no informative evaluation batches')
    out = {}
    for name,row in sums.items():
        out[name] = dict(ratio=sqrt(row['error']/total), worse=row['worse'],
                         active=row['active'], meanGain=sum(row['gains'])/len(batches),
                         maxGain=max(row['gains']))
    out.update(rect_premise=rect_premise, ratio_premise=ratio_premise)
    return out


def main():
    directory = Path(__file__).parent
    result = {}
    for filename in ('witness-guard-stats.json','witness-guard-secondary.json'):
        d = json.loads((directory/filename).read_text())
        rows = []
        for s in d['scenarios']:
            batches = [{'cal':[Moments.from_record(x) for x in b['cal']],
                        'test':Moments.from_record(b['test'])} for b in s['batches']]
            r = evaluate(batches,d['protocol']['cap'])
            for name,expected in s['res'].items():
                for field,value in expected.items():
                    assert abs(r[name][field]-value)<1e-11
            assert r['rect_premise']==s['premise']
            rows.append(dict(calLag=s['calLag'],testLag=s['testLag'],**r))
            print(filename,s['calLag'],s['testLag'],
                  {k:round(r[k]['ratio'],6) for k in s['res']|{'ratio_guard':0}},
                  'ratio premise',r['ratio_premise'])
        result[filename] = rows
    (directory/'witness-guard-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print('GUARD_AGGREGATE_REPLAY_PASS')


if __name__ == '__main__':
    main()
