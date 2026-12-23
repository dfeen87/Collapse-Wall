"""Independent exhaustive finite-set tests of Section 4.1."""
from itertools import product
def subsets(items):
    xs = list(items)
    for mask in range(1 << len(xs)):
        yield {xs[i] for i in range(len(xs)) if mask & (1 << i)}
structures = policies = 0
witnesses = {}
for n in range(4):
    for m in range(4):
        U, O = set(range(n)), set(range(m))
        for pi in product(range(m), repeat=n):
            R = set(pi)
            for H in subsets(U):
                OH = {pi[i] for i in H}
                for F in subsets(U):
                    structures += 1
                    OF = {pi[i] for i in F}
                    star = O - OF
                    bmax = {i for i in U if not any(pi[j] == pi[i] for j in F)}
                    assert {i for i in U if pi[i] in star} == bmax
                    assert R & star == R - OF
                    assert star & OH == OH - OF
                    assert all(pi[i] not in star for i in F)
                    if U == H | F:
                        assert R - OF == OH - OF
                    elif R - OF != OH - OF:
                        witnesses.setdefault('cover needed', (U, O, pi, H, F))
                    if star != R - OF:
                        witnesses.setdefault('unreachable safe observations', (U, O, pi, H, F))
                    if H.isdisjoint(F) and OH & OF:
                        witnesses.setdefault('collision despite disjoint H,F', (U, O, pi, H, F))
                    for A in subsets(O):
                        policies += 1
                        safe = all(pi[i] not in A for i in F)
                        assert safe == (A <= star)
                        if safe:
                            assert R & A <= R - OF
                            assert {i for i in U if pi[i] in A} <= bmax
                            assert A & OH <= OH - OF
                            if A & OH != OH - OF:
                                witnesses.setdefault('safe need not maximize service', (U, O, pi, H, F, A))
assert len(witnesses) == 4, witnesses
print(f'exhaustive: {structures} structures, {policies} policies; all assertions passed')
for name, example in witnesses.items():
    print(f'{name}: {example}')
# Explicit partial and total collision examples with disjoint H and F.
pi, H, F, O = (0, 0, 1), {0, 2}, {1}, {0, 1}
OH, OF = {pi[i] for i in H}, {pi[i] for i in F}
assert OH & OF == {0} and OH - OF == {1}
assert (O - OF) & OH == {1}
pi, H, F, O = (0, 0), {0}, {1}, {0}
OH, OF = {pi[i] for i in H}, {pi[i] for i in F}
assert OH <= OF and not ((O - OF) & OH)
print('explicit partial separation and total collision examples passed')
