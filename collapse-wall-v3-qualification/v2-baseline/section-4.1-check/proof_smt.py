"""Section 4.1: Z3 refutation checks over arbitrary (possibly empty) sets."""
import sys
from z3 import *
I, OSort = DeclareSort('Instance'), DeclareSort('Observation')
u, v = Consts('u v', I)
o = Const('o', OSort)
U = Function('U', I, BoolSort())
H = Function('H', I, BoolSort())
F = Function('F', I, BoolSort())
O = Function('O', OSort, BoolSort())
P = Function('pi', I, OSort)
Q = Function('accept', OSort, BoolSort())
def A(x): return And(O(x), Q(x))
def OF(x): return Exists(v, And(U(v), F(v), P(v) == x))
def OH(x): return Exists(v, And(U(v), H(v), P(v) == x))
def R(x): return Exists(v, And(U(v), P(v) == x))
def STAR(x): return And(O(x), Not(OF(x)))
def safe(policy): return ForAll(u, Implies(And(U(u), F(u)), Not(policy(P(u)))))
def subset(p, q): return ForAll(o, Implies(p(o), q(o)))
range_axiom = ForAll(u, Implies(U(u), O(P(u))))
cover = ForAll(u, Implies(U(u), Or(H(u), F(u))))
checks = [
    ('safe iff A subset O minus OF',
     safe(A) == subset(A, STAR), []),
    ('O minus OF is safe', safe(STAR), []),
    ('safe reachable acceptance bounded by R minus OF',
     Implies(safe(A), subset(lambda x: And(R(x), A(x)),
                              lambda x: And(R(x), Not(OF(x))))), []),
    ('maximum reachable set is realized by STAR',
     ForAll(o, And(R(o), STAR(o)) == And(R(o), Not(OF(o)))), []),
    ('instance characterization for STAR',
     ForAll(u, Implies(U(u), STAR(P(u)) == Not(OF(P(u))))), []),
    ('safe accepted instances lie in Bmax',
     Implies(safe(A), ForAll(u, Implies(And(U(u), A(P(u))), Not(OF(P(u)))))), []),
    ('honest service bound', Implies(safe(A),
     subset(lambda x: And(A(x), OH(x)),
            lambda x: And(OH(x), Not(OF(x))))), []),
    ('honest service maximum realized by STAR',
     ForAll(o, And(STAR(o), OH(o)) == And(OH(o), Not(OF(o)))), []),
    ('under U=H union F, reachable maximum equals OH minus OF',
     ForAll(o, And(R(o), Not(OF(o))) == And(OH(o), Not(OF(o)))), [cover]),
]
ok = True
print('Z3 version:', get_version_string())
for name, claim, assumptions in checks:
    s = Solver()
    s.set(timeout=10000)
    s.add(range_axiom, *assumptions, Not(claim))
    result = s.check()
    print(f'{name}: {result}')
    if result != unsat:
        ok = False
        print(s.model() if result == sat else s.reason_unknown())
# Non-vacuity and deliberately false variants; each must be satisfiable.
c = Const('c', I)
sanity = [
    ('range and cover admit nonempty F', [range_axiom, cover, U(c), F(c)]),
    ('without cover the reachable equality can fail',
     [range_axiom, Not(ForAll(o, And(R(o), Not(OF(o))) == And(OH(o), Not(OF(o)))))]),
    ('safe policy need not maximize honest service',
     [range_axiom, safe(A), Not(ForAll(o, And(A(o), OH(o)) == And(OH(o), Not(OF(o)))))]),
]
for name, assertions in sanity:
    s = Solver()
    s.set(timeout=10000)
    s.add(*assertions)
    result = s.check()
    print(f'{name}: {result}')
    if result != sat:
        ok = False
        if result == unknown: print(s.reason_unknown())
extra = [
    ('collapse excludes honest service for every safe policy',
     Implies(And(safe(A), subset(OH, OF)),
             ForAll(o, Not(And(A(o), OH(o)))))),
    ('partial separation: STAR serves some and excludes colliding honest observations',
     Implies(And(Exists(o, And(OH(o), OF(o))),
                 Exists(o, And(OH(o), Not(OF(o))))),
             And(Exists(o, And(OH(o), STAR(o))),
                 Exists(o, And(OH(o), OF(o), Not(STAR(o))))))),
]
for name, claim in extra:
    s = Solver()
    s.set(timeout=10000)
    s.add(range_axiom, Not(claim))
    result = s.check()
    print(f'{name}: {result}')
    if result != unsat:
        ok = False
        print(s.model() if result == sat else s.reason_unknown())
sys.exit(0 if ok else 1)
