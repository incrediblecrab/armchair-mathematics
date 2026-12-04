```python
from sympy.polys.rings import ring
from sympy import ZZ, igcd
from functools import reduce
from collections import Counter

R, x, t, u = ring("x,t,u", ZZ)
A, T, U = ring("t,u", ZZ)

def templates(N, c):
    tape = [x,t,u][:c+1]
    out = {}
    def go(roots):
        if len(roots) == 1:
            q = tape[-1]
            out.setdefault(tuple(sorted(q.items())), q)
        if len(tape) == N:
            return
        k = len(tape)
        for i in range(k):
            for j in range(i,k):
                rr = (roots-{i,j})|{k}
                if len(rr) > N-k:
                    continue
                for q in (tape[i]+tape[j], tape[i]*tape[j]):
                    if q in tape:
                        continue
                    tape.append(q)
                    go(rr)
                    tape.pop()
    go(set(range(len(tape))))
    return list(out.values())

def equations(q, lam):
    cs = {0:A(-lam), 1:A(-2*lam), 2:A(-2*lam)}
    for (i,j,k), a in q.items():
        cs[i] = cs.get(i,A.zero) + A.term_new((j,k),a)
    return [g for g in cs.values() if g]

for c in range(3):
    qs = templates(6,c)
    unresolved = []
    gc = Counter()
    for q in qs:
        eqs = equations(q,4)
        g = int(reduce(igcd,(abs(p.LC) for p in eqs if p.is_ground),0))
        gc[g] += 1
        if not g:
            unresolved.append(str(q))
    print("scalar leaves",c,"distinct outputs",len(qs),"constant-gcd histogram",gc)
    print("no nonzero constant equation:",unresolved[:40])
```
