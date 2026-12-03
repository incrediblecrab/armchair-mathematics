```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as F
from math import gcd, lcm, comb
from time import monotonic

C = [c for h in (3,2,1) for c in combinations(range(5),h)]
I = {c:i for i,c in enumerate(C)}
ok = [[len(a)>=len(b) and all(x<=y for x,y in zip(a,b)) for b in C] for a in C]
A = {h:[i for i,c in enumerate(C) if len(c)==h and 4 not in c] for h in (1,2,3)}
def tableaux(L):
    hh = [3]*L[2]+[2]*(L[1]-L[2])+[1]*(L[0]-L[1])
    def rec(t):
        if len(t)==len(hh): yield t
        else:
            for i in A[hh[len(t)]]:
                if not t or ok[t[-1]][i]: yield from rec(t+(i,))
    yield from rec(())
def digit(h,j): return 1 << (2*(14-5*h-j))
@cache
def minor(i):
    return [(sum(digit(h,j) for h,j in enumerate(p)),
             (-1)**sum(x>y for x,y in combinations(p,2))) for p in permutations(C[i])]
@cache
def poly(i,j):
    f=Counter()
    for a,x in minor(i):
        for b,y in minor(j): f[a+b]+=x*y
    return {d:v for d,v in f.items() if v}
@cache
def pair(i,j):
    f=poly(i,j).copy(); out=[]
    while f:
        d=max(f); w=f[d]
        rows=[[j for j in range(5) for _ in range((d//digit(h,j))%4)] for h in range(3)]
        a,b=(I[tuple(row[u] for row in rows if len(row)>u)] for u in range(2))
        pol=poly(a,b)
        assert ok[a][b] and max(pol)==d and pol[d]==1
        out.append((a,b,w))
        for k,x in pol.items():
            f[k]=f.get(k,0)-w*x
            if not f[k]: del f[k]
    return out
@cache
def straight(t):
    for h,(i,j) in enumerate(zip(t,t[1:])):
        if not ok[i][j]:
            rest=t[:h]+t[h+2:]; v=Counter()
            for a,b,w in pair(i,j):
                for u,x in straight(tuple(sorted(rest+(a,b)))): v[u]+=w*x
            return tuple((u,x) for u,x in v.items() if x)
    return ((t,1),)
@cache
def repl(i,j):
    c=C[i]
    return I[tuple(x for x in c if x!=j)+(4,)],(-1)**(len(c)-1-c.index(j))
def transfer(t,j,s):
    g=[(i,h) for i,h in Counter(t).items() if j in C[i]]
    fixed=tuple(i for i in t if j not in C[i])
    v=Counter()
    def rec(p,s,t,w):
        if p==len(g):
            if not s:
                for u,x in straight(tuple(sorted(t))): v[u]+=w*x
            return
        i,h=g[p]; a,sign=repl(i,j)
        for k in range(min(h,s)+1):
            rec(p+1,s-k,t+(i,)*(h-k)+(a,)*k,w*comb(h,k)*sign**k)
    rec(0,s,fixed,1)
    return v
def blocks(m,L):
    by=defaultdict(list)
    for t in tableaux(L):
        c=[0]*4
        for i in t:
            for j in C[i]: c[j]+=1
        r=tuple(z%m for z in c)
        if r[0]==0<r[3] and r[0]<=r[1]<=r[2]<=r[3]: by[r].append((t,c))
    return by
def equations(tc,s):
    rows=defaultdict(list)
    for i,(t,c) in enumerate(tc):
        for j,z in enumerate(c):
            if z>=s:
                for u,x in transfer(t,j,s).items():
                    if x: rows[u].append((i,x,z-s))
    return sorted(rows.values(),key=len)
def primitive(v):
    g=gcd(*v.values())
    return {j:x//g for j,x in v.items()} if g>1 else v
def echelon(rows,n,p=0):
    piv={}
    for v in rows:
        if p: v={i:x%p for i,x in v.items() if x%p}
        else: v={i:x for i,x in v.items() if x}
        while v:
            i=min(v); z=v[i]
            if i not in piv:
                if p:
                    a=pow(z,-1,p); v={j:a*y%p for j,y in v.items()}
                piv[i]=v if p else primitive(v)
                break
            b=piv[i]
            if p: a=1; k=z
            else:
                g=gcd(b[i],z); a=b[i]//g; k=z//g
            if a!=1: v={j:a*x for j,x in v.items()}
            for j,x in b.items():
                h=v.get(j,0)-k*x
                if p: h%=p
                if h: v[j]=h
                else: v.pop(j,None)
            if not p and v: v=primitive(v)
        if len(piv)==n: break
    return piv
def raw(rows,q=0):
    return ({i:x*(1+d*q) for i,x,d in row} for row in rows)
def coordinates(piv,n):
    # Images of unit rows modulo the size-m row space over Q.
    H={}
    for i in reversed(range(n)):
        if i not in piv: H[i]={i:F(1)}; continue
        v=Counter(); b=piv[i]
        for j,x in b.items():
            if j!=i:
                for k,y in H[j].items(): v[k]-=F(x,b[i])*y
        H[i]={k:y for k,y in v.items() if y}
    return H
def compressed(D,m,H):
    # After the size-m gauge, size-2m edges have weight 1/(1+(m+d)q).
    out=[]
    for row in D:
        groups=defaultdict(Counter)
        for i,x,d in row:
            for k,y in H[i].items(): groups[m+d][k]+=x*y
        vs={h:{k:y for k,y in v.items() if y} for h,v in groups.items()}
        vs={h:v for h,v in vs.items() if v}
        if vs:
            a=lcm(*(x.denominator for v in vs.values() for x in v.values()))
            out.append({h:{k:int(a*y) for k,y in v.items()} for h,v in vs.items()})
    return sorted(out,key=lambda a:sum(map(len,a.values())))
def evalrows(E,q):
    for groups in E:
        ds={h:1+h*q for h in groups}
        z=lcm(*ds.values()); v=Counter()
        for h,b in groups.items():
            for j,x in b.items(): v[j]+=x*(z//ds[h])
        yield v
def run(m,u):
    st=monotonic(); stats=Counter(); samples=[]; unequal=[]
    for v in range(2,u+1):
        for w in range(1,v+1):
            L=(u,v,w)
            for r,tc in blocks(m,L).items():
                n=len(tc); stats['blocks']+=1; stats['columns']+=n
                U=equations(tc,m)
                if len(echelon(raw(U),n,1009))==n:
                    stats['full_by_single']+=1; continue
                D=equations(tc,2*m)
                if len(echelon(raw(U+D),n,1009))==n:
                    stats['full_by_stack']+=1; continue
                P=echelon(raw(U),n); h=n-len(P)
                if not h:
                    stats['full_over_Q']+=1; continue
                E=compressed(D,m,coordinates(P,n))
                s=len(echelon(evalrows(E,0),h)); R=n-h+s
                if R==n:
                    stats['full_over_Q']+=1; continue
                S=len(echelon(raw(U+D,7),n,1009))
                stats['deficient']+=1; stats['nullity_sum']+=n-R
                stats['with_double']+=bool(D); stats['double_on_single_kernel']+=bool(E)
                if S!=R: unequal.append((L,r,n,R,S))
                # After clearing each row's denominators its degree is <= len(groups)-1.
                # Any (s+1)-minor is zero if there are too few rows or if it
                # vanishes at more distinct rational points than its degree.
                bound=sum(sorted((len(g)-1 for g in E),reverse=True)[:s+1]) if len(E)>s else 0
                if bound: stats['interpolated']+=1
                for q in range(1,bound+1):
                    sq=len(echelon(evalrows(E,q),h))
                    if sq>s:
                        print('EXACT JUMP',m,L,r,n,R,'q',q,'rank',n-h+sq,flush=True)
                        raise SystemExit
                stats['largest_degree_bound']=max(stats['largest_degree_bound'],bound)
                if D: samples.append((bool(bound),bool(E),n-R,L,r,len(U),len(D),n,R,S))
            straight.cache_clear()
    print('m,width',m,u,'sec',round(monotonic()-st,2),dict(stats),'unequal',unequal,
          'examples',sorted(samples,reverse=True)[:3],flush=True)

start=monotonic()
for m in (3,4):
    for u in range(2*m,3*m):
        if monotonic()-start>215: break
        run(m,u)
```
