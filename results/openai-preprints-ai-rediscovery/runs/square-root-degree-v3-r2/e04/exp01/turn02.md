```python
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd, lcm, sqrt
from collections import defaultdict
from scipy.optimize import linprog

def K(n,k,a):
    return sum((-1)**i*comb(a,i)*comb(n-a,k-i)
               for i in range(max(0,k-n+a),min(a,k)+1))

def scan(h):
    m=8-h
    cells=[(a,b) for a in range(h+1) for b in range(m+1)
           if (a,b)<(h-a,m-b)]
    w=[comb(h,a)*comb(m,b) for a,b in cells]
    H=[v*(h-2*a) for v,(a,b) in zip(w,cells)]
    L=[v*(m-2*b) for v,(a,b) in zip(w,cells)]
    allrows=[(k,l) for k in range(h+1) for l in range(m+1)]
    odd={s for s in allrows if sum(s)%2}
    R={s:[v*K(h,s[0],a)*K(m,s[1],b) for v,(a,b) in zip(w,cells)] for s in odd}

    @lru_cache(None)
    def front(forbid):
        E=[R[s] for s in forbid]
        @lru_cache(None)
        def support(p,q):
            c=[p*u+q*v for u,v in zip(H,L)]
            scale=max(1,max(map(abs,c)))
            z=linprog([-v/scale for v in c], A_eq=E or None,
                      b_eq=[0]*len(E) if E else None,bounds=(-1,1),method='highs-ds')
            assert z.success
            for den in [10000,1000000,100000000]:
                g=[F(float(x)).limit_denominator(den) for x in z.x]
                lam=[F(-float(x)*scale).limit_denominator(den) for x in z.eqlin.marginals]
                if (max(map(abs,g))<=1 and all(sum(x*y for x,y in zip(row,g))==0 for row in E)
                    and sum(x*y for x,y in zip(c,g)) ==
                    sum(abs(cc-sum(z*row[i] for z,row in zip(lam,E)))
                        for i,cc in enumerate(c))):
                    break
            else: raise ArithmeticError((h,forbid,p,q))
            return abs(sum(x*y for x,y in zip(H,g))/128),abs(sum(x*y for x,y in zip(L,g))/128)
        def split(P,Q):
            a,b=P; u,v=Q
            if a<=u or v<=b: return {P,Q}
            p,q=v-b,a-u
            D=lcm(p.denominator,q.denominator)
            p,q=int(p*D),int(q*D); g=gcd(p,q); p//=g; q//=g
            T=support(p,q)
            if p*T[0]+q*T[1]==p*a+q*b: return {P,Q}
            assert p*T[0]+q*T[1]>p*a+q*b
            return split(P,T)|split(T,Q)
        V=split(support(1,0),support(0,1))
        return sorted((a,b) for a,b in V if not any((a,b)!=(u,v) and a<=u and b<=v for u,v in V))

    def wins(a,b,k,l,lo,hi):
        pts=[lo,hi]
        if k and l and b:
            x=(a*l/(b*k))**2
            if lo<x and (hi is None or x<hi): pts.append(x)
        for x in pts:
            if x is None:
                if a*a>k or (not k and b*b>l): return True
            else:
                e=k*x+l-a*a*x-b*b
                if e<0 or e*e<4*a*a*b*b*x: return True
        return False

    knots=sorted({F(1)}|{F(j-l,k-i) for k,l in allrows for i,j in allrows
                           if k!=i and F(j-l,k-i)>1})
    domains=[(x,x,x) for x in knots]+[(x,y,(x+y)/2 if y else x+1)
             for x,y in zip(knots,knots[1:]+[None])]
    leftovers=defaultdict(set); raw=0; cases=0
    for lo,hi,mid in domains:
        for cap in sorted({k*mid+l for k,l in allrows}):
            S=frozenset((k,l) for k,l in allrows if k*mid+l<=cap)
            if not {(1,0),(0,1)}<=S: continue
            k,l=next((k,l) for k,l in allrows if k*mid+l==cap)
            V=front(tuple(sorted(odd-S))); cases+=1
            if not any(wins(a,b,k,l,lo,hi) for a,b in V): continue
            raw+=1
            ch=2**(max(i+j for i,j in S if i)-1)
            cm=2**(max(i+j for i,j in S if j)-1)
            for u in range(h,int(max(a for a,b in V)*ch)+1):
                for v in range(m,int(max(b for a,b in V)*cm)+1):
                    a,b=F(u,ch),F(v,cm)
                    if any((b-y)*(s-x)>(t-y)*(a-x) for (x,y),(s,t) in zip(V,V[1:])): continue
                    if wins(a,b,k,l,lo,hi):
                        leftovers[(tuple(sorted(S)),a,b)].add((lo,hi,k,l))
    print("h",h,"domains",len(domains),"cases",cases,"LP-survivors",raw,
          "lattice survivor triples",len(leftovers),flush=True)
    byS=defaultdict(list)
    for (S,a,b),dom in leftovers.items(): byS[S].append((a,b,dom))
    for S,pts in byS.items():
        maximal=[s for s in S if not any(s!=r and s[0]<=r[0] and s[1]<=r[1] for r in S)]
        pairs=[(str(a),str(b)) for a,b,_ in pts]
        print(" maximal rows",maximal,"pairs",pairs[:32],"count",len(pairs),
              "domains",sorted(set((str(u),str(v),k,l) for a,b,D in pts for u,v,k,l in D)),
              flush=True)
for h in range(1,8): scan(h)
```
