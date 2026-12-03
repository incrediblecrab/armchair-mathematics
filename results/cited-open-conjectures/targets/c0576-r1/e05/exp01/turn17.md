```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import comb
from pysat.solvers import Solver
import time

E=255
def sub(x,y): return x&y==x
def pts(g): return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k): return [sum(c) for c in combinations(pts(E),k)]
Q=[(17<<i)|(17<<j) for i,j in combinations(range(4),2) if (i,j)!=(0,2)]
L=masks(2);H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H;fl=[0,*pts(E),*G,E]
inc={l:[h for h in H if sub(l,h)] for l in L}
def join(x,y):return min((g for g in fl if sub(x|y,g)),key=int.bit_count)
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))
reps=sorted({min((f[l],f[k]) for f in autos) for l in L for k in L if join(l,k)==E and not l&k})
pairs=[(x,y,x&y,join(x,y)) for x,y in combinations(G,2) if not sub(x,y) and not sub(y,x)]

# Certify the residual box missing from single-row bound propagation.
# For nonpencil H meeting A at p, C=cl(p+B). If H meets C only at p,
# pack H,A,C above p. Otherwise l joins p to another point of H∩C.
# In [l,E] all incident planes cost at least b_l; the two distinct
# planes through the marks cost at least b_l+u and b_l+v by the
# two-edge inequality in a plane. Keeping H's own cost c_H gives
#              12+(k_l-1)b_l >= u+v+(k_l-1)b_l+c_H.
# The same proof applies with the marks exchanged. No residual nefness.
methods=Counter()
for A,B in reps:
    for h in H:
        if sub(A,h) or sub(B,h):
            other=B if sub(A,h) else A
            assert (h&other).bit_count()<=1
            methods["pencil: pack with opposite line"]+=1
        elif not h&(A|B):
            methods["disjoint triple packing"]+=1
        else:
            a,b=(A,B) if h&A else (B,A)
            p=h&a
            assert p.bit_count()==1
            c=join(p,b)
            assert c in H and (c&a)==p
            if (h&c)==p:
                methods["point triple packing"]+=1
            else:
                q=next(q for q in pts(h&c) if q!=p)
                l=p|q
                j=join(a,l)
                assert l in L and len({h,c,j})==3 and all(z in inc[l] for z in (h,c,j))
                assert sub(b,c) and sub(a,j) and l not in (a,b)
                methods["cancel crossing-line height"]+=1
    for l in L:
        if l in (A,B):continue
        # A nonpencil plane covering l bounds b_l directly. Otherwise
        # a pencil plane bounds it by c_H minus the marked line height.
        assert any(not sub(A,h) and not sub(B,h) for h in inc[l]) or any(
            sub(m,h) and l!=m for h in inc[l] for m in (A,B))
print("residual-box certificates for 19 ordered skew-pair orbits x 41 planes:",dict(methods))
for s in (0,1):
    ans={}
    for v in range(2,7):
        u=12-s-v
        if u<v:continue
        p=165+sum((x-11)*comb(x,2)-comb(x,3) for x in (u,v))
        if not s:
            # All residual heights are zero; independently evaluate V.
            for A,B in reps:
                b={l:(u if l==A else v if l==B else 0) for l in L}
                c={h:u*sub(A,h)+v*sub(B,h) for h in H}
                V=1728-sum(x**3 for x in c.values())
                for l,x in b.items():
                    m=len(inc[l])-1
                    V+=m*x**3-3*x*x*(12+m*x-sum(c[h] for h in inc[l]))
                assert V==0
        else:assert p==0
        ans[u,v]=p
    print("s",s,"signed Euler by (u,v)",ans)

# s=2. Enumerate all projections relevant to the Euler formula.
# h0(L)=2 forces h0(H)=2 on every incident plane, including pencils.
# Consequently the exact contribution of this line is 1 minus the
# sum of marked heights on lines skew to it. Plane excess two in a
# marked pencil contributes minus its mark; all other heights 0/1
# cancel out of the signed Euler formula.
t0=time.monotonic()
for A,B in reps:
    variables={g:i+1 for i,g in enumerate(g for g in G if g not in (A,B))}
    clauses=set()
    def implication(xs,out):
        z=[-variables[x] for x in xs]
        if out is not None:z.append(variables[out])
        clauses.add(tuple(sorted(z)))
    for l in L:
        if l not in variables:continue
        for h in inc[l]:implication([l],h)
    for x,y,meet,j in pairs:
        if x not in variables or y not in variables:continue
        if any(sub(m,j) and not sub(m,x) and not sub(m,y) for m in (A,B)):continue
        # Original two-demand packing cancels both marked contributions.
        # If both residuals are 2, both meet and join residuals must be 2.
        implication([x,y],meet if meet in variables else None)
        if j!=E:implication([x,y],j if j in variables else None)
    pr=[g for g in variables if g in L or g in inc[A] or g in inc[B]]
    cnt=Counter();examples={};total=0
    with Solver(name="g3",bootstrap_with=clauses) as sol:
        while sol.solve():
            model=set(x for x in sol.get_model() if x>0)
            yes={g for g in pr if variables[g] in model}
            sol.add_clause([-variables[g] if g in yes else variables[g] for g in pr])
            total+=1
            N=sum(l in yes for l in L)
            ma=sum(h in yes for h in inc[A])+sum(l in yes and not set(inc[l])&set(inc[A]) for l in L)
            mb=sum(h in yes for h in inc[B])+sum(l in yes and not set(inc[l])&set(inc[B]) for l in L)
            for u,v in ((8,2),(7,3),(6,4),(5,5)):
                P=u*v+N-u*ma-v*mb
                if P>=0:continue
                # Nonpencil plane heights are <=2. The tallest pencil
                # plane has base mark plus 2 if any selected, else plus
                # either 0 or 1. Take a safe range.
                low=max(u+2*bool(yes.intersection(inc[A])),v+2*bool(yes.intersection(inc[B])))
                hi=max(u+1+bool(yes.intersection(inc[A])),v+1+bool(yes.intersection(inc[B])))
                for t in range(max(6,low),min(9,hi)+1):
                    cnt[u,v,t]+=1
                    examples.setdefault((u,v,t),(P,sorted(yes)))
    print("marks",A,B,"projections",total,"negative by (u,v,t)",dict(cnt),
          "first negative projection",next(iter(examples.items()),None),flush=True)
print("seconds",round(time.monotonic()-t0,2))
```
