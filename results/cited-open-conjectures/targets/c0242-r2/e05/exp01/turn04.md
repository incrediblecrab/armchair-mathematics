```python
from math import comb, gcd, isqrt, lcm, log
from itertools import product
from bisect import bisect_left
from collections import Counter, defaultdict
from time import monotonic
from sympy import Matrix

end = monotonic() + 255
P = [p for p in range(2, 506) if all(p % j for j in range(2, isqrt(p)+1))]
def check():
    if monotonic() > end:
        raise TimeoutError

def settled(n):
    return n+1-max(p for p in P if p <= n+1) <= 3

def sums(a, I):
    z = [(0, 0)]
    for j,i in enumerate(I):
        v = a[i]
        e = 1 << (2*j)
        z = z + [(x+v,c|e) for x,c in z] + [(x-v,c|(2*e)) for x,c in z]
    return z

def cuts(a, R, N, limit):
    opt = {(i,) for i in R}
    order = sorted(R, key=lambda i: abs(a[i]))
    for j in range(2,min(limit,len(R)-1)+1):
        opt.add(tuple(sorted(order[:j])))
        opt.add(tuple(sorted(order[-j:])))
    g = gcd(*(a[i] for i in R))
    unit = {i:a[i]//g for i in R}
    sparse = set()
    for p in P:
        if p > N: break
        q = p
        while q <= N*N:
            I = tuple(i for i in R if unit[i] % q)
            if len(I)>limit or len(I)==len(R): break
            if I:
                opt.add(I)
                if len(I)<=8: sparse.add(I)
            q *= p
    sparse = sorted(sparse)
    for k,I in enumerate(sparse):
        for J in sparse[:k]:
            U=tuple(sorted(set(I)|set(J)))
            if len(U)<=min(limit,17) and len(U)<len(R): opt.add(U)
    ans=[]
    for I in opt:
        J=tuple(i for i in R if i not in I)
        if not J: continue
        m=gcd(*(a[i] for i in J))
        b=sum(abs(a[i]) for i in J)
        mass=sum(abs(a[i]) for i in I)
        gain=(log(m//g)+max(0.,log(mass/b)))/len(I)
        ans.append((gain,-len(I),I,J,m,b))
    return sorted(ans,reverse=True)

def short_equation(a, I, m, bound):
    # Whatever the other digits are, this partial sum is 0 mod m
    # and lies in [-bound,bound].
    t=max(I,key=lambda i:abs(a[i]))
    if abs(a[t]) > bound + sum(abs(a[i]) for i in I if i!=t):
        return {t:1}
    if m==1: return None
    v={i:a[i]%m for i in I if a[i]%m}
    if not v: return None
    multipliers={1}
    if m <= 601:
        multipliers.update(range(1,m//2+1))
    else:
        for x in v.values():
            g=gcd(x,m); q=m//g
            inv=pow(x//g,-1,q)
            for k in (1,2,3): multipliers.add(k*inv%q)
    for s in multipliers:
        if not s: continue
        b={i:((s*x+m//2)%m)-m//2 for i,x in v.items()}
        b={i:x for i,x in b.items() if x}
        if not b: continue
        mass=sum(map(abs,b.values()))
        if mass<m:
            i=max(b,key=lambda i:abs(b[i]))
            if 2*abs(b[i])>mass: return {i:1}
            return b
    return None

def projected_equation(a,I,m,bound):
    k=len(I)//2
    L=sorted((x%m,x,c) for x,c in sums(a,I[:k]))
    hits=[]
    for y,c in sums(a,I[k:]):
        r=-y%m
        lo=bisect_left(L,(r,-y-bound,-1))
        hi=bisect_left(L,(r,-y+bound+1,-1))
        if len(hits)+hi-lo>900: return None
        hits.extend(e|(c<<(2*k)) for _,_,e in L[lo:hi])
    assert 0 in hits
    cols=[tuple((0,1,-1)[(c>>(2*j))&3] for c in hits) for j in range(len(I))]
    seen={}
    for i,col in zip(I,cols):
        if not any(col): return {i:1}
        if col in seen: return {i:1,seen[col]:-1}
        neg=tuple(-x for x in col)
        if neg in seen: return {i:1,seen[neg]:1}
        seen[col]=i
    # Select a small subset of actual rows; validate any resulting
    # rational equation against EVERY local assignment before using it.
    basis={}; rows=[]; p=65537
    for row in zip(*cols):
        v=list(row)
        for j in range(len(v)):
            z=v[j]%p
            if not z: continue
            if j not in basis:
                inv=pow(z,-1,p)
                basis[j]=[x*inv%p for x in v]
                rows.append(row)
                break
            w=basis[j]
            for t in range(j,len(v)): v[t]=(v[t]-z*w[t])%p
        if len(rows)==len(I): return None
    for eq in Matrix(rows).nullspace():
        den=lcm(*(int(x.q) for x in eq))
        v=[int(x*den) for x in eq]
        if all(sum(x*y for x,y in zip(v,row))==0 for row in zip(*cols)):
            return {i:x for i,x in zip(I,v) if x}
    return None

def kernels(N):
    h=(N+1)//2
    original=[(-1)**i*comb(N,i) for i in range(h)]
    a=dict(enumerate(original))
    trail=[]; free=[]
    while a:
        check()
        for i in list(a):
            if a[i]==0:
                free.append(i); del a[i]
        if not a: break
        g=gcd(*a.values())
        a={i:x//g for i,x in a.items()}
        R=tuple(sorted(a))
        if len(R)==1:
            eq={R[0]:1}
        else:
            C=cuts(a,R,N,19)
            eq=None
            for score,_,I,J,m,b in C:
                if score<=0: break
                eq=short_equation(a,I,m,b)
                if eq is not None: break
            if eq is None:
                for score,_,I,J,m,b in C:
                    check()
                    if score<=0: break
                    eq=projected_equation(a,I,m,b)
                    if eq is not None: break
        if eq is None: break
        p=min(eq,key=lambda i:(abs(eq[i]),-abs(a[i]),i))
        v=eq.pop(p); w=a.pop(p)
        trail.append((p,v,eq))
        a={i:v*x-w*eq.get(i,0) for i,x in a.items()}

    residual=len(a)
    print("REDUCED",N,"active",residual,"independent of remaining sum",len(free),
          "eliminations",len(trail),flush=True)
    K=[]; nodes=0
    def lift(x):
        nonlocal nodes
        for vals in product((-1,0,1),repeat=len(free)):
            nodes+=1
            if nodes%4096==0: check()
            u=dict(x); u.update(zip(free,vals))
            for i,v,e in reversed(trail):
                y=-sum(z*u[j] for j,z in e.items())
                if y%v or abs(y)>abs(v): break
                u[i]=y//v
            else:
                word=tuple(u[i] for i in range(h))
                assert sum(x*y for x,y in zip(original,word))==0
                K.append(word)
    if a:
        R=tuple(sorted(a)); plan=[]
        while R:
            check()
            if len(R)<=10:
                I,J,m,b=R,(),0,0
                C=[]
            else:
                C=cuts(a,R,N,9)
                _,_,I,J,m,b=C[0]
            bins=defaultdict(list)
            for x,c in sums(a,I):
                bins[x%m if m else x].append((x,c))
            for z in bins.values(): z.sort()
            guards=[]; used=set()
            for _,__,A,B,gm,gb in C:
                if gm in used or gm==1: continue
                used.add(gm)
                if len(A)>8: continue
                residues={x%gm for x,c in sums(a,A)}
                period=gm//gcd(*(a[i] for i in R))
                if len(residues)*2<period:
                    guards.append((len(residues)/period,gm,residues))
            guards.sort(key=lambda t:t[0])
            plan.append((I,m,b,bins,guards[:8])); R=J

        def search(k,t,codes):
            nonlocal nodes
            nodes+=1
            if nodes%8192==0: check()
            if k==len(plan):
                assert t==0
                x={i:(0,1,-1)[(c>>(2*j))&3]
                   for (I,*_),c in zip(plan,codes) for j,i in enumerate(I)}
                lift(x); return
            I,m,b,bins,guards=plan[k]
            for _,gm,res in guards:
                if -t%gm not in res: return
            z=bins.get(-t%m if m else -t)
            if z:
                lo=bisect_left(z,(-t-b,-1)); hi=bisect_left(z,(-t+b+1,-1))
                for j in range(lo,hi):
                    x,e=z[j]; codes.append(e); search(k+1,t+x,codes); codes.pop()
        search(0,0,[])
    else:
        lift({})
    U=set(K)
    assert len(U)==len(K) and (0,)*h in U and {tuple(-x for x in u) for u in U}==U
    return K,nodes

def glue(N,K):
    H=[Counter() for _ in range(3)]; W={}
    for u,v,bit in product(K,K,(0,1)):
        f=[None]*(N+2); f[0]=bit; i=0
        for edge in range(N+1):
            s=edge%2; j=N+2*s-i
            z=(u,v)[s][min(i,j)-s]
            y=f[i]+(z if j<i else -z)
            if y not in (0,1): break
            assert f[j] is None
            f[j]=y; i=j
        else:
            assert i==N+1 and None not in f
            if min(f)==max(f): continue
            r=f[:]; c=[]
            while r:
                c.append(r[0]); r=[y-x for x,y in zip(r,r[1:])]
            d=max(j for j,x in enumerate(c) if x)
            assert d<N
            for s in (1,2,3):
                n=N+s
                if s>1:
                    y=sum(comb(n,j)*c[j] for j in range(d+1))
                    if y not in (0,1): break
                    f.append(y)
                H[s-1][n-d]+=1
                if n-d>=3 and (n,n-d) not in W:
                    W[n,n-d]=(tuple(k for k,x in enumerate(f) if x),d,c[d],
                              sum(comb(n+1,j)*c[j] for j in range(d+1)))
    return H,W

for N in range(243,501,2):
    if all(settled(N+s) for s in (1,2,3)): continue
    start=monotonic()
    try: K,nodes=kernels(N)
    except TimeoutError:
        print("INCOMPLETE",N,flush=True)
        break
    H,W=glue(N,K)
    print("COMPLETE",N,"kernels",len(K),"nodes",nodes,"seconds",round(monotonic()-start,2),
          "hist",[dict(z) for z in H],"witnesses",W,flush=True)
    if any(d>=4 for z in H for d in z): break
```
