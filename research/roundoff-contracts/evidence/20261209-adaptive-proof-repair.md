# Repair adaptive proof extraction — #241

Registered run 48173220191 rejected at exact merge
023d39be411ffa6dd26e3b4f894fc5aaca9306ce, artifact 16223043250.
Probe e3581ef8d6e97fa1a2a390f3b5028bce8a3f3f54833e024b9113c6bc923d029f,
diagnostic f4bb8e4e10a207ca411ea73a313c80692d5883e6e84d66922f89d382fa5574e5,
exit1, parser error at 3821. Earlier source extraction began at first
let x in theorem statement rather than at branch of proof body, so
copied statement tail and duplicate proof header. Remove exactly that
12-line duplicate block. Existing adaptiveOracle_sound and
refinedEnclose_outside inventories were ordinary; adaptiveRefine_sound
unaccepted. No statement, algorithm or dependency changes.
Corrected candidate SHA256 b8a900eae0882b8c15c859cd1ef5927076f3c1dedee214e1e48ae0b128eb671d.
Registered rerun required.
