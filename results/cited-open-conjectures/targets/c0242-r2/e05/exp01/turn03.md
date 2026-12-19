```python
from math import comb, gcd, isqrt, log, prod
from collections import Counter, defaultdict
from bisect import bisect_left
from itertools import product
from time import monotonic

deadline = monotonic() + 260
P = [p for p in range(2, 606) if all(p % j for j in range(2, isqrt(p)+1))]
def settled(n):
    return n+1-max(p for p in P if p <= n+1) <= 3

def kernels(N):
    h = (N+1)//2
    a = [(-1)**i * comb(N,i) for i in range(h)]
    D = [[(0,0), (v,1<<(2*i)), (-v,2<<(2*i))] for i,v in enumerate(a)]
    independent = []
    def check():
        if monotonic() > deadline:
            raise TimeoutError
    def sums(I):
        out = [(0,0)]
        for i in I:
            out = [(x+y,c|e) for x,c in out for y,e in D[i]]
        return out
    def split(I):
        left,right = [],[]
        l=r=1
        for i in sorted(I,key=lambda i:-len(D[i])):
            if l <= r:
                left.append(i); l *= len(D[i])
            else:
                right.append(i); r *= len(D[i])
        return left,right,l,r
    def local(I,mod,bound,cap):
        left,right,l,r = split(I)
        if max(l,r)>180000: return None
        bins = defaultdict(list)
        for x,c in sums(left):
            bins[x%mod if mod else x].append((x,c))
        for b in bins.values(): b.sort()
        out=[]
        for x,c in sums(right):
            b=bins.get(-x%mod if mod else -x)
            if not b: continue
            lo=bisect_left(b,(-x-bound,-1))
            hi=bisect_left(b,(-x+bound+1,-1))
            if len(out)+hi-lo>cap: return None
            out.extend((x+y,c|e) for y,e in b[lo:hi])
        return out
    def candidates(R,G,M,S,power,unions):
        if len(R)<=1: return []
        base=gcd(*(G[i] for i in R))
        opts={(i,) for i in R}
        order=sorted(R,key=lambda i:M[i])
        for seq in (order,order[::-1]):
            size=1
            for j,i in enumerate(seq):
                size*=S[i]
                if size>power or j+1==len(R): break
                opts.add(tuple(sorted(seq[:j+1])))
        sparse=set()
        for p in P:
            if p>N: break
            q=p
            while q<=N*p:
                I=tuple(i for i in R if (G[i]//base)%q)
                if len(I)==len(R) or prod(S[i] for i in I)>power: break
                if I:
                    opts.add(I)
                    if len(I)<=8: sparse.add(I)
                q*=p
        if unions:
            sparse=sorted(sparse)
            for k,I in enumerate(sparse):
                for J in sparse[:k]:
                    U=tuple(sorted(set(I)|set(J)))
                    if len(U)<len(R) and prod(S[i] for i in U)<=min(power,3**16):
                        opts.add(U)
        choices=[]
        for I in opts:
            J=tuple(i for i in R if i not in I)
            if not J: continue
            m=gcd(*(G[i] for i in J))
            b=sum(M[i] for i in J)
            size=prod(S[i] for i in I)
            mass=sum(M[i] for i in I)
            gain=log(m//base)+max(0.,log(mass/b))
            choices.append((gain/max(1.,log(size)), -log(size), I, J, m, b))
        return sorted(choices,reverse=True)

    while D:
        check()
        G=[gcd(*(x for x,c in d)) for d in D]
        remove=[i for i,g in enumerate(G) if not g]
        if remove:
            for i in reversed(remove):
                independent.append([c for x,c in D.pop(i)])
            continue
        M=[max(abs(x) for x,c in d) for d in D]
        S=list(map(len,D))
        R=tuple(range(len(D)))
        if prod(S)<=3**21:
            out=local(R,0,0,100000)
            if out is not None:
                independent.append([c for x,c in out])
                D=[]
                break
        for score,_,I,J,m,b in candidates(R,G,M,S,3**20,True):
            check()
            if score==0: break
            size=prod(S[i] for i in I)
            out=local(I,m,b,min(750,size-1))
            if out is None: continue
            restricted=False
            for i in I:
                mask=0
                for _,c in D[i]: mask|=c
                keep={c&mask for _,c in out}
                d=[t for t in D[i] if t[1] in keep]
                if len(d)<len(D[i]):
                    D[i]=d; restricted=True
            if not restricted:
                for i in reversed(I): D.pop(i)
                D.append(out)
            break
        else:
            score=0
        if score==0: break

    nodes=0
    if D:
        # Keep the surviving blocks, but allow conditional (nonzero-RHS)
        # searches instead of requiring another unconditional reduction.
        G=[gcd(*(x for x,c in d)) for d in D]
        M=[max(abs(x) for x,c in d) for d in D]
        S=list(map(len,D))
        R=tuple(range(len(D)))
        plan=[]
        while R:
            check()
            if len(R)==1:
                I,J,m,b=R,(),0,0
                choices=[]
            else:
                choices=candidates(R,G,M,S,12000,True)
                _,_,I,J,m,b=choices[0]
            vals=sums(I)
            bins=defaultdict(list)
            for x,c in vals:
                bins[x%m if m else x].append((x,c))
            for z in bins.values(): z.sort()
            # Each guard describes a DIFFERENT projection of all remaining
            # assignments. The filters may overlap; rejection is necessary.
            guards=[]
            used=set()
            for _,__,A,B,gm,gb in choices:
                if gm in used or gm==1 or prod(S[i] for i in A)>1800:
                    continue
                used.add(gm)
                residues={x%gm for x,c in sums(A)}
                period=gm//gcd(*(G[i] for i in R))
                if len(residues)*2 < period:
                    guards.append((len(residues)/period,gm,residues))
            guards.sort(key=lambda t:t[0])
            plan.append((m,b,bins,guards[:5]))
            R=J
        out=[]
        def search(k,t,c):
            nonlocal nodes
            nodes+=1
            if not nodes%8192: check()
            if k==len(plan):
                assert t==0
                out.append(c)
                return
            m,b,bins,guards=plan[k]
            for _,gm,res in guards:
                if -t%gm not in res: return
            z=bins.get(-t%m if m else -t)
            if not z: return
            if len(z)==1:
                x,e=z[0]
                if abs(t+x)<=b: search(k+1,t+x,c|e)
            else:
                l=bisect_left(z,(-t-b,-1)); r=bisect_left(z,(-t+b+1,-1))
                for j in range(l,r):
                    x,e=z[j]; search(k+1,t+x,c|e)
        search(0,0,0)
        independent.append(out)
    codes=[0]
    for part in independent: codes=[c|e for c in codes for e in part]
    K=[tuple((0,1,-1)[(c>>(2*i))&3] for i in range(h)) for c in codes]
    assert len(set(K))==len(K) and (0,)*h in K
    assert all(sum(x*y for x,y in zip(a,u))==0 for u in K)
    assert {tuple(-x for x in u) for u in K}==set(K)
    return K,nodes

def glue(N,K):
    H=[Counter() for _ in range(3)]
    witnesses={}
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
                if n-d>=3 and (n,n-d) not in witnesses:
                    witnesses[n,n-d]=(tuple(k for k,x in enumerate(f) if x),d,c[d],
                                      sum(comb(n+1,j)*c[j] for j in range(d+1)))
    return H,witnesses

for N in range(217,601,2):
    if all(settled(N+s) for s in (1,2,3)): continue
    start=monotonic()
    try: K,nodes=kernels(N)
    except TimeoutError:
        print("INCOMPLETE",N,flush=True)
        break
    H,W=glue(N,K)
    print("COMPLETE",N,"kernels",len(K),"conditional nodes",nodes,
          "seconds",round(monotonic()-start,2),"hist",[dict(z) for z in H],"witnesses",W,flush=True)
    if any(d>=4 for z in H for d in z): break
```
