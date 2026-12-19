```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import sympy as sp

def mask(s): return sum(1 << (int(i)-1) for i in s)
def sub(s,t): return s&t == s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1)
def join(ss):
    z=0
    for s in ss:z|=s
    return z

A,B=map(mask,('15','37'))
E=255
points=[1<<i for i in range(8)]
pairs=list(map(mask,('15','26','37','48')))
nonbases={i|j for i,j in combinations(pairs,2) if i|j!=A|B}
bases=[s for s in range(256) if s.bit_count()==4 and s not in nonbases]
rank=[max((s&b).bit_count() for b in bases) for s in range(256)]
flats=[s for s in range(256) if all(rank[s|p]>rank[s] for p in points if not sub(p,s))]
proper=[s for s in flats if s not in (0,E)]
assert len(bases)==65 and len(proper)==77

# Direct application of (1.1). On a repeated factor S, subtract the
# element-sum relation for i in S\predecessor and j in successor\S.
# Every remaining nonzero term has one more distinct flat.
@lru_cache(None)
def deg(m):
    if any(not (sub(s,t) or sub(t,s)) for s,t in combinations(m,2)):return 0
    distinct=sorted(set(m),key=lambda s:rank[s])
    if len(distinct)==3:return 1
    s=next(s for s in distinct if m.count(s)>1)
    chain=[0]+distinct+[E]; n=chain.index(s)
    i=(s^chain[n-1])&-(s^chain[n-1])
    j=(s^chain[n+1])&-(s^chain[n+1])
    rest=list(m);rest.remove(s)
    return -sum(k*deg(tuple(sorted(rest+[t]))) for t in proper if t!=s
                if (k:=int(sub(i,t))-int(sub(j,t))))
def y(s):
    return Counter({g:int(sub(points[0],g))-int(sub(s,g)) for g in proper})
def proddeg(a,b,c):
    return sum(x*y*z*deg(tuple(sorted((s,t,g)))) for s,x in a.items() if x
               for t,y in b.items() if y for g,z in c.items() if z)
edges=list(map(mask,('15','16','25','26'))); core=mask('1256')
coeff={s:1 for s in edges};coeff[core]=-2
f=Counter({g:sum(k*y(s)[g] for s,k in coeff.items()) for g in proper})
b=y(B)
for label,d in [('F',f),('Y37',b)]:
    z=Counter(proddeg(d,d,{g:1}) for g in proper)
    print(label,'direct Chow degree(D^2 x_G) histogram:',sorted(z.items()))
    assert z=={0:77}
print('direct Chow cubic coefficients for (3F+vY37)^3, increasing powers of v:',
      [27*proddeg(f,f,f),27*proddeg(f,f,b),9*proddeg(f,b,b),proddeg(b,b,b)])

# LLPP simplicial K-generators q_S=1-[L_{Y_S}^{-1}]. Their monomial
# Euler characteristics are the dragon Hall-Rado indicators:
# every nonempty submultiset J must have rk(union J)>|J|.
# Compute this directly from the 65 bases, not from the rank-four P formula.
t,v=sp.symbols('t v')
labels=edges+[core,B]
exps=[t]*4+[-2*t,v]
def binpol(z,n):
    return sp.prod(z-j for j in range(n))/sp.factorial(n)
def hr(m):
    return all(rank[join(labels[i] for i in J)]>len(J)
               for k in range(1,len(m)+1) for J in combinations(m,k))
eul=0
for k in range(4):
    mons=list(combinations_with_replacement(range(len(labels)),k))
    accepted=[m for m in mons if hr(m)]
    contribution=sum((-1)**k*sp.prod(binpol(exps[i],n) for i,n in Counter(m).items())
                     for m in accepted)
    print('K monomial degree',k,'Hall-Rado accepted / total',len(accepted),len(mons),
          'Euler contribution',sp.factor(contribution))
    eul+=contribution
P=sp.factor(-eul)
print('direct K result P(tF+vY37):',P,'; budget-three P:',sp.factor(P.subs(t,3)))
assert sp.expand(P-(t-1)*(1-v))==0
```
