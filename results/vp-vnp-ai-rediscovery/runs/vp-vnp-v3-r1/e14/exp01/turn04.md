```python
from collections import Counter
import sympy as S
from sympy.polys.rings import ring

R,x,t,u = ring("x,t,u", S.ZZ)
T,U = S.symbols("T U")
targets = {5:(1,4,1,4,2), 7:(2,1,5,1,4)}
stats = Counter()
hits = {}

def test(c,k,q):
    # Both targets require all five x-degrees even before specialization.
    if not set(range(5)) <= {i for i,j,h in q}:
        return
    for p,target in targets.items():
        stats[p,c,"support"] += 1
        cs = {}
        for (i,j,h),a in q.items():
            a = int(a) % p
            if a:
                cs.setdefault(i,{})[j,h] = a
        for i,b in enumerate(target):
            d = cs.setdefault(i,{})
            a = (d.get((0,0),0)-b) % p
            if a:
                d[0,0] = a
            else:
                d.pop((0,0),None)
        if any(len(d)==1 and (0,0) in d for d in cs.values()):
            continue
        stats[p,c,"after_ground"] += 1
        fs = [sum(a*T**j*U**h for (j,h),a in d.items())
              for d in cs.values() if d]
        if not fs:
            basis = []
        elif c==1:
            g = S.Poly(fs[0],T,modulus=p)
            for f in fs[1:]:
                g = g.gcd(S.Poly(f,T,modulus=p))
                if g.degree()==0:
                    break
            if g.degree()==0:
                continue
            basis = [g.monic().as_expr()]
        else:
            assert c==2
            gb = S.groebner(fs,T,U,modulus=p)
            if any(f.is_ground for f in gb.polys):
                continue
            basis = list(gb)
        stats[p,c,"feasible"] += 1
        if p not in hits or k<hits[p][0]:
            hits[p] = (k,str(q),basis)

for c in range(3):
    tape = [x,t,u][:c+1]
    seen = {}
    def go(roots):
        k = len(tape)
        if roots.bit_count()==1:
            q = tape[-1]
            if set(range(5)) <= {i for i,j,h in q}:
                key = tuple(sorted(q.items()))
                if k < seen.get(key,(8,None))[0]:
                    seen[key] = (k,q)
        if k==7:
            return
        for i in range(k):
            for j in range(i,k):
                rr = (roots & ~((1<<i)|(1<<j))) | (1<<k)
                if rr.bit_count()>7-k:
                    continue
                for q in (tape[i]+tape[j], tape[i]*tape[j]):
                    if q not in tape:
                        tape.append(q)
                        go(rr)
                        tape.pop()
    go((1<<len(tape))-1)
    for k,q in seen.values():
        test(c,k,q)

for p in targets:
    print("characteristic",p,"counts (support, after_ground, feasible) by scalar leaves:",
          [tuple(stats[p,c,s] for s in ("support","after_ground","feasible")) for c in range(3)])
print("algebraic-closure hits:",hits)
# Three scalar leaves plus x would require four leaves and three binary
# gates, hence a tree using x just once; its output cannot be quartic.
```
