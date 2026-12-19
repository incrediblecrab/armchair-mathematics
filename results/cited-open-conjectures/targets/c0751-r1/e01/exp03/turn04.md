```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from math import gcd, lcm
from functools import reduce
from time import monotonic
import sympy as sp

S14=[(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
     (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16=S14+[(-3,-3),(3,3)]
S18=S16+[(-3,3),(3,-3)]
A1=([(3*i-1,-1) for i in range(-1,3)]
    +[(2*i-1,0) for i in range(-5,7) if i!=1]
    +[(3*i+1,1) for i in range(-2,2)]+[(-1,2)])

def scale(k,a): return tuple(k*x for x in a)
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def norm(a):
    g=reduce(gcd,a,0)
    if not g: return a
    if next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)
def pivot(a): return next(i for i,x in enumerate(a) if x)
def rem(B,r):
    for p,t in B:
        if r[p]:
            h=r[p]
            r=norm(tuple(t[p]*x-h*y for x,y in zip(r,t)))
    return r
def add(B,r):
    r=norm(rem(B,r))
    if not any(r): return B
    p=pivot(r)
    if p==len(r)-1: return None
    return tuple(sorted([(q,norm(tuple(r[p]*x-t[p]*y for x,y in zip(t,r))) if t[p] else t)
                         for q,t in B]+[(p,r)]))
def basis_union(states):
    kept=[]
    for b in sorted(states,key=lambda b:(len(b),b)):
        if not any(all(not any(rem(b,r)) for _,r in a) for a in kept):
            kept.append(b)
    return kept

def search(label,P,budget):
    start=monotonic(); N=len(P)
    D=defaultdict(list)
    for i,j in combinations(range(N),2):
        a,b=P[j][0]-P[i][0],P[j][1]-P[i][1]
        if (a,b)<(0,0): i,j,a,b=j,i,-a,-b
        g=gcd(a,b)
        D[a//g,b//g].append((i,j,g))
    # Work in units where consecutive heights differ by two:
    # heights c_i-(n_i-1),...,c_i+(n_i-1). The c_i are unrestricted real.
    I=sp.eye(2*N+1)
    n=list(I.row(i) for i in range(N))
    c=list(I.row(N+i) for i in range(N))
    one=I.row(2*N)
    j=next(j for j in range(2,N)
           if (P[1][0]-P[0][0])*(P[j][1]-P[0][1])!=(P[1][1]-P[0][1])*(P[j][0]-P[0][0]))
    rows=[c[0],c[1],c[j]]
    twice=sorted((v,T) for v,T in D.items() if len(T)==2)
    for v,((i,j,g),(k,l,h)) in twice:
        rows.extend([h*(c[j]-c[i])-g*(c[l]-c[k]),
                     h*(n[i]+n[j]-2*one)-g*(n[k]+n[l]-2*one)])
    R,piv=sp.Matrix.vstack(*rows).rref()
    free=[i for i in range(2*N) if i not in piv]
    J=free+[2*N]
    rows={p:[-v for v in R.row(t)[:,J]] for t,p in enumerate(piv)}
    forms=[rows[i] if i in rows else [int(i==j) for j in J] for i in range(2*N+1)]
    den=lcm(*(int(sp.denom(x)) for a in forms for x in a))
    forms=[tuple(int(den*x) for x in a) for a in forms]
    n,c,C=forms[:N],forms[N:2*N],forms[-1]
    def reduced(B,fs):
        # A common positive denominator, not per-term normalization:
        # exact exponents must retain their scale for parity cancellation.
        d=lcm(*(r[p] for p,r in B))
        substs=[(p,scale(d//r[p],r)) for p,r in B]
        out=[]
        for a in fs:
            r=scale(d,a)
            for p,t in substs:
                if a[p]: r=sub(r,scale(a[p],t))
            out.append(r)
        return out,d*den
    def feasible(B):
        ns,d=reduced(B,n)
        return all(any(a[:-1]) or (a[-1]>=d and a[-1]%d==0) for a in ns)
    def constrain(B,rs):
        for r in rs:
            B=add(B,r)
            if B is None: return None
        return B if feasible(B) else None

    states=[()]
    for v,((i,j,g),(k,l,h)) in sorted(twice,key=lambda p:p[1][0][2]==p[1][1][2]):
        if g==h:
            opts=[(sub(n[i],n[a]),sub(n[j],n[b])) for a,b in ((k,l),(l,k))]
        else:
            L=(scale(h,n[i]),scale(h,n[j]),scale(2*g,C))
            Q=(scale(g,n[k]),scale(g,n[l]),scale(2*h,C))
            opts=[tuple(sub(a,b) for a,b in zip(L,q)) for q in permutations(Q)]
            for a,b,e in ((0,1,2),(0,2,1),(1,2,0)):
                for f,s,t in ((0,1,2),(0,2,1),(1,2,0)):
                    opts.append((sub(L[a],L[b]),sub(Q[f],Q[s]),
                                 sub(scale(2,L[a]),Q[t]),sub(L[e],scale(2,Q[f]))))
        states=basis_union({q for B in states for rules in opts if (q:=constrain(B,rules)) is not None})
    print(label,"maximal twice-block spaces",len(states),
          "dimensions mod shear",dict(Counter(len(free)-len(b) for b in states)),flush=True)

    # For any footprint direction consisting only of ordinary two-site
    # lines and isolated sites, the slope multiset must be zero over F_2.
    # Otherwise one lifted line direction has odd excess, implying odd m.
    # For a pair of span g, r=lcm(spans)/g. Clear denominators by
    # 1+X^(4*lcm(spans)); the quotient for this pair has g terms.
    eqs=[]
    for v,T in D.items():
        if len(T)<=2 or len({i for i,j,g in T}|{j for i,j,g in T})!=2*len(T): continue
        f=reduce(gcd,(g for i,j,g in T))
        T=[(i,j,g//f) for i,j,g in T]
        L=lcm(*(g for i,j,g in T))
        odd=set()
        for i,j,g in T:
            r=L//g
            for sign in (-1,1):
                for sig in (-1,1):
                    a=plus(sub(c[j],c[i]),plus(scale(sign,n[i]),scale(sig,n[j])))
                    for h in range(g):
                        t=scale(r,plus(a,scale(2+4*h,C)))
                        odd.symmetric_difference_update([t])
        if odd: eqs.append((v,tuple(sorted(odd))))
    eqs.sort(key=lambda t:(len(t[1]),t[0]))
    print(label,"additional ordinary-line polynomial identities",
          [(v,len(e)) for v,e in eqs],flush=True)

    for v,eq in eqs:
        stack=list(states); visited=set(); out=set()
        while stack:
            if monotonic()-start>budget or len(visited)>16000:
                print(label,"stopped before completing block",v,"keeping prior superset",flush=True)
                break
            B=stack.pop()
            if B in visited: continue
            visited.add(B)
            ts,d=reduced(B,eq)
            odd=sorted(x for x,k in Counter(ts).items() if k%2)
            if not odd:
                out.add(B); continue
            # Every odd-multiplicity exponent must match another such
            # exponent. Choose the one with the fewest equality branches.
            best=None
            for a in odd:
                opts={norm(sub(a,b)) for b in odd if a!=b and a[:-1]!=b[:-1]}
                if best is None or len(opts)<len(best): best=opts
                if not best: break
            for r in best:
                q=add(B,r)
                if q is not None and q not in visited and feasible(q): stack.append(q)
        else:
            states=basis_union(out)
            print(label,"block",v,"spaces",len(states),"visited",len(visited),flush=True)
            continue
        break
    hist=Counter()
    for B in states:
        vs,d=reduced(B,n+c)
        single=all(not any(a[:-1]) and a[-1]==d for a in vs[:N])
        flat=all(not any(a) for a in vs[N:])
        hist[len(free)-len(B),single,flat]+=1
    print(label,"(remaining dimension, all singleton, centers affine):",dict(hist),flush=True)
    symbols=[sp.Symbol(("N" if j<N else "C")+str(j%N)) for j in free]+[1]
    for B in sorted(states,key=len)[:3]:
        vs,d=reduced(B,n+c)
        print(label,"n and shear-normalized centers",
              [str(sum(x*y for x,y in zip(a,symbols))/sp.Integer(d)) for a in vs],flush=True)

for label,P,budget in (("S14",S14,32),("S16",S16,32),("S18",S18,35),("A1",A1,20)):
    search(label,P,budget)
```
