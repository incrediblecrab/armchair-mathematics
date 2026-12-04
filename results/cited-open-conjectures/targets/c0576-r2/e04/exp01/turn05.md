```python
from itertools import combinations
from collections import Counter
from math import comb

def enlarge(S,x):
    return S | sum(1<<(x^y) for y in range(32) if S>>y&1)
lev=[{1}]
for k in range(5):
    lev.append({enlarge(S,x) for S in lev[-1] for x in range(1,32) if not S>>x&1})
lev=list(map(sorted,lev))
flats=sum(lev,[])
idx={F:i for i,F in enumerate(flats)}
rk={F:k for k,fs in enumerate(lev) for F in fs}
def sub(A,B): return A&B==A
def ker(n): return sum(1<<x for x in range(32) if (x&n).bit_count()%2==0)
N={ker(n):n for n in range(1,32)}
E=lev[5][0]
T=ker(16)

# The five-index seed is a central 5-circuit. A shear sets the first
# four exterior lifts to 1,2,4,8. The only remaining lift is 15 or 31.
for u in (15,31):
    ns=(1,2,4,8,u)
    A=E
    for n in ns: A &= ker(n)
    cap=max(sum(ker(n)>>x&1 for n in ns) for x in range(1,32) if not A>>x&1)
    print("last lift",u,"exterior intersection rank",rk[A],
          "max row coverage outside intersection",cap,
          "five heights total",20,"interval upper bound",6*cap)

ns=(16,1,2,4,8,31)
heavy={ker(n) for n in ns}
lb=[0]*len(flats)
ub=[(0,0,0,3,4,6)[rk[F]] for F in flats]
for F in lev[3]:
    if not sub(F,T): ub[idx[F]]=2
for H in heavy: lb[idx[H]]=4
lb[idx[E]]=6

# In [A,B], reserve mass z(G)-z(A) on G and the individual lower
# bounds on every atom C not in G. The resulting integer inequality is
# z(G)+sum_C z(C)-k*z(A)-z(B)<=0. The case G=A reserves just the atoms.
# Also use ordinary monotonicity. For a lower bound on z(A) when only a
# subset of atoms is heavy, include the two-atom versions separately.
cuts=set()
def cut(pairs):
    d=Counter()
    for F,q in pairs: d[idx[F]]+=q
    cuts.add(tuple(sorted((i,q) for i,q in d.items() if q)))
for k in range(5):
    for A in lev[k]:
        all_at=[C for C in lev[k+1] if sub(A,C)]
        for C in all_at: cut(((A,1),(C,-1)))
        for j in range(k+2,6):
            for B in lev[j]:
                if not sub(A,B): continue
                at=[C for C in all_at if sub(C,B)]
                for C,D in combinations(at,2):
                    cut(((C,1),(D,1),(A,-1),(B,-1)))
                for G in [A]+[G for t in range(k+1,j) for G in lev[t]
                               if sub(A,G) and sub(G,B)]:
                    out=[C for C in at if not sub(C,G)]
                    cut([(G,1),(A,-len(out)),(B,-1)]+[(C,1) for C in out])
for sweep in range(30):
    changed=0
    for row in cuts:
        m=sum(q*(lb[i] if q>0 else ub[i]) for i,q in row)
        assert m<=0, ("infeasible",row,m)
        for i,q in row:
            if q>0:
                v=min(ub[i],lb[i]+(-m)//q)
                changed+=v!=ub[i]
                ub[i]=v
            else:
                v=max(lb[i],ub[i]-(-m)//(-q))
                changed+=v!=lb[i]
                lb[i]=v
    if not changed: break
assert not changed
for k in (3,4):
    print("rank",k,"height intervals",sorted(Counter(
        (lb[idx[F]],ub[idx[F]]) for F in lev[k]).items()))
assert all(lb[idx[H]]==ub[idx[H]] for H in lev[4])
b={H:lb[idx[H]] for H in lev[4]}
def data(R): return tuple(sorted(b[H] for H in lev[4] if sub(R,H)))
groups=Counter((lb[idx[R]],ub[idx[R]],data(R)) for R in lev[3])
print("Line center types (min c,max c,incident b):",sorted(groups.items()))

# Blowup quartic: E^3 over a line pushes to the line; E^4 integrates
# to deg N=3(1-k). A restricted to the line has degree a-sum b.
def vc(c,bb): return -4*c**3*(6-sum(bb))+3*(1-len(bb))*c**4
vp=6**4-sum(x**4 for x in b.values())
vlow=vp+sum(n*vc(l,bb) for (l,u,bb),n in groups.items())
vmax=vp+sum(n*max(vc(c,bb) for c in range(l,u+1))
              for (l,u,bb),n in groups.items())
print("Quartic after points, at least heights, upper bound:",vp,vlow,vmax)
def chi(n,d):
    from math import prod,factorial
    return prod(d+i for i in range(1,n+1))//factorial(n)
qp=chi(4,-6)+sum(chi(3,-j) for x in b.values() for j in range(1,x+1))
dq=set()
for (l,u,bb),n in groups.items():
    dq.update(sum(chi(1,-6+sum(bb)+j*(1-len(bb)))*chi(2,-j)
                  for j in range(1,c+1)) for c in range(l,u+1))
print("Independent Euler after points, possible line corrections:",qp,sorted(dq))
print("Number of distinct exact interval cuts:",len(cuts))
```
