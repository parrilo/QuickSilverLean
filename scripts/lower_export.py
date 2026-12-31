#!/usr/bin/env python3
"""Round the 160 table entries to multiples of 2^-16 and write them for Lean.

Input: Jason/lower_bound/Dec29_CurrentLB_1.497387/certificate/test.json (read only).
Output: data/lower/table.json and LeanCertificates/Lower/TableData.lean."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.join(here, '..')
z = json.load(open(os.path.join(root, '../Jason/lower_bound/Dec29_CurrentLB_1.497387/certificate/test.json')))['z']
t = [round(a * 2**16) for a in z]
assert len(t) == 160 and t[0] == t[32] == 0
json.dump({'scale': 65536, 'c': t[:32], 'F': t[32:]}, open(os.path.join(root, 'data/lower/table.json'), 'w'))
def arr(l):
    out, line = [], ' '
    for i, a in enumerate(l):
        w = ' %d%s' % (a, ',' if i + 1 < len(l) else ''); 
        if len(line) + len(w) > 98: out.append(line); line = ' '
        line += w
    return '\n'.join(out + [line])
open(os.path.join(root, 'LeanCertificates/Lower/TableData.lean'), 'w').write('''import Mathlib.Data.Int.Notation

/-! # The seven-bit table, in units of `2^-16`. Written by `scripts/lower_export.py`. -/

namespace Lower.Fix

def cT : Array ℤ := #[
%s]

def fT : Array ℤ := #[
%s]

end Lower.Fix
''' % (arr(t[:32]), arr(t[32:])))
