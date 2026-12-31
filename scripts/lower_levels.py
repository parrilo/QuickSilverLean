#!/usr/bin/env python3
"""Print the rational mode parameters used by LeanCertificates/Lower/Levels.lean."""
import importlib.util, os
sp = importlib.util.spec_from_file_location('t', os.path.join(os.path.dirname(__file__), 'lower_table_check.py'))
m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
from fractions import Fraction as Q
P, M = Q(m.P, m.PD), Q(m.MN, m.MD); C1, C2 = Q(m.C1N, m.CD), Q(m.C2N, m.CD)
fmt = lambda z: '(%d, %d)' % (z.numerator, z.denominator)
print('levels', m.LV, 'base', m.BASE, '/', m.LEVD)
print('C1', C1, 'C2', C2)
