```python
from math import comb, gcd, isqrt, prod, log
from itertools import product
from collections import Counter, defaultdict
from bisect import bisect_left, bisect_right
from time import monotonic

end = monotonic() + 255
P = [p for p in range(2, 505) if all(p % i for i in range(2, isqrt(p)+1))]
def settled(n):
    return n + 1 - max(p for p in P if p <= n+1) <= 3

def kernels(N):
    h = (N+1)//2
    a = [(-1)**i * comb(N,i) for i in range(h)]
    D = [[(0,0),(x,1<<(2*i)),(-x,2<<(2*i))] for i,x in enumerate(a)]
    independent = []
    rounds = 0

    def sums(I):
        out = [(0,0)]
        for i in I:
            out = [(v+w,c|e) for v,c in out for w,e in D[i]]
        return out

    def match(I,mod,bound,cap):
        L,R = [],[]
        l = r = 1
        for i in sorted(I,key=lambda i:-len(D[i])):
            if l <= r:
                L.append(i); l *= len(D[i])
            else:
                R.append(i); r *= len(D[i])
        if max(l,r) > 160000:
            return None
        bins = defaultdict(list)
        for v,c in sums(L):
            bins[v%mod if mod else v].append((v,c))
        for b in bins.values():
            if len(b)>1:
                b.sort()
        out = []
        for w,e in sums(R):
            b = bins.get((-w)%mod if mod else -w)
            if not b:
                continue
            if len(b)==1:
                v,c = b[0]
                if abs(v+w)<=bound:
                    out.append((v+w,c|e))
            else:
                lo = bisect_left(b,(-w-bound,-1))
                hi = bisect_left(b,(-w+bound+1,-1))
                if len(out)+hi-lo>cap:
                    return None
                out.extend((v+w,c|e) for v,c in b[lo:hi])
            if len(out)>cap:
                return None
        return out

    while D:
        if monotonic()>end:
            raise TimeoutError
        rounds += 1
        m = len(D)
        G = [gcd(*(v for v,c in d)) for d in D]
        for i in reversed(range(m)):
            if not G[i]:
                independent.append([c for v,c in D.pop(i)])
        if len(D)!=m:
            continue
        common = gcd(*G)
        G = [v//common for v in G]
        M = [max(abs(v) for v,c in d)//common for d in D]
        sizes = [len(d) for d in D]
        allI = tuple(range(m))
        if prod(sizes) <= 3**19:
            out = match(allI,0,0,100000)
            if out is not None:
                independent.append([c for v,c in out])
                break

        cand = set((i,) for i in allI)
        small = sorted(allI,key=lambda i:M[i])
        for order in (small, small[::-1]):
            z = 1
            for j,i in enumerate(order):
                z *= sizes[i]
                if z>3**19 or j+1==m: break
                cand.add(tuple(sorted(order[:j+1])))
        sparse = []
        for p in P:
            if p>N: break
            q=p
            while q<=N*p:
                I=tuple(i for i in allI if G[i]%q)
                if len(I)==m or prod(sizes[i] for i in I)>3**18:
                    break
                if I:
                    cand.add(I)
                    if len(I)<=8:
                        sparse.append(I)
                q*=p
        sparse=list(set(sparse))
        for j,I in enumerate(sparse):
            for J in sparse[:j]:
                U=tuple(sorted(set(I).union(J)))
                if len(U)<m and prod(sizes[i] for i in U)<=3**15:
                    cand.add(U)
        choices=[]
        for I in cand:
            rest=set(allI).difference(I)
            if not rest: continue
            mod=gcd(*(G[i] for i in rest))
            b=sum(M[i] for i in rest)
            mass=sum(M[i] for i in I)
            size=prod(sizes[i] for i in I)
            if mod==1 and mass<=b: continue
            # Order estimates only. No rejection of an assignment uses a float.
            gain=log(mod)+max(0.,log(mass/b))
            choices.append((gain/max(1.,log(size)), -log(size), I, mod*common,b*common))
        progressed=False
        for _,__,I,mod,b in sorted(choices,reverse=True):
            if monotonic()>end: raise TimeoutError
            size=prod(sizes[i] for i in I)
            out=match(I,mod,b,min(350,size-1))
            if out is None: continue
            assert out
            masks = [0]*len(I)
            for k,i in enumerate(I):
                for v,c in D[i]: masks[k] |= c
            restricted=False
            for i,mask in zip(I,masks):
                seen={c&mask for v,c in out}
                d=[t for t in D[i] if t[1] in seen]
                if len(d)<len(D[i]):
                    D[i]=d; restricted=True
            if not restricted:
                for i in reversed(I): D.pop(i)
                D.append(out)
            progressed=True
            break
        if not progressed:
            print("STALLED",N,"rounds",rounds,"residual domain sizes",dict(Counter(sizes)),
                  "log2 choices",round(sum(log(s,2) for s in sizes),1),flush=True)
            return None
    codes=[0]
    for part in independent:
        codes=[c|e for c in codes for e in part]
    K=[tuple((0,1,-1)[(c>>(2*i))&3] for i in range(h)) for c in codes]
    assert len(set(K))==len(K) and (0,)*h in K
    assert all(sum(x*y for x,y in zip(u,a))==0 for u in K)
    assert {tuple(-x for x in u) for u in K}==set(K)
    return K,rounds

def glue(N,K):
    H=[Counter() for s in range(3)]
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

for N in range(199,501,2):
    if all(settled(N+s) for s in (1,2,3)): continue
    start=monotonic()
    try: result=kernels(N)
    except TimeoutError:
        print("INCOMPLETE",N,flush=True)
        break
    if result is None: break
    K,rounds=result
    H,W=glue(N,K)
    print("COMPLETE",N,"kernels",len(K),"rounds",rounds,"seconds",round(monotonic()-start,2),
          "offset histograms",[dict(t) for t in H],"witnesses",W,flush=True)
    if any(d>=4 for t in H for d in t): break
```
