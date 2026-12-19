```python
from math import gcd
from functools import reduce, lru_cache
from collections import Counter
from time import monotonic

E = [(4*j+i,4*j+(i+1)%4) for j in range(2) for i in range(4)]
E += [(i,i+4) for i in range(4)] + [(0,2),(5,7)]
adj = [[] for _ in range(8)]
for j,(u,v) in enumerate(E):
    adj[u].append((v,j))
    adj[v].append((u,j))
cycles = set()
def dfs(s,u,seen,m):
    for v,j in adj[u]:
        if v==s and seen.bit_count()>=3:
            cycles.add(m|1<<j)
        elif v>s and not (seen>>v)&1:
            dfs(s,v,seen|1<<v,m|1<<j)
for s in range(8):
    dfs(s,s,1<<s,0)
cycles = sorted(cycles,key=lambda c:(c.bit_count(),c))
sigs = [0,1,3,5,6,7,15,17,18,19,20,21,22,23,25,26,27,28,30,51,53,54,60,83,85,90,99]
cuts = [sum(1<<j for j,(u,v) in enumerate(E) if (s>>u ^ s>>v)&1) for s in range(128)]
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

def vertices(p):
    odd=[tuple(bits(c)) for c in cycles if (c&p).bit_count()%2]
    masks=[]
    for m in sorted((p^t for t in cuts),key=int.bit_count):
        if not any(j&m==j for j in masks): masks.append(m)
    R=[(0,0)+tuple(int(i==j) for j in range(14)) for i in range(14)]
    for m in masks:
        v=tuple((m>>j)&1 for j in range(14))
        R.extend([(0,1)+v,(1,7)+tuple(7*x for x in v)])
    A=[]
    for h,n,*l in R:
        vals=[h,n-7*h,*l,*[sum(l[j] for j in js)-n for js in odd]]
        A.append(sum(1<<j for j,x in enumerate(vals) if x==0))
    nf=16+len(odd)
    rem=set(range(14))
    while rem:
        def score(t):
            f=[v[2+t]-v[0] for v in R]
            return sum(x>0 for x in f)*sum(x<0 for x in f),t
        t=min(rem,key=score)
        rem.remove(t)
        f=[v[2+t]-v[0] for v in R]
        neg=[i for i in range(len(R)) if f[i]<0]
        pos=[i for i in range(len(R)) if f[i]>0]
        keep=[i for i in range(len(R)) if f[i]>=0]
        col=1<<nf
        B=[R[i] for i in keep]
        D=[A[i] | (col if not f[i] else 0) for i in keep]
        if neg and pos:
            rows=[bytearray((len(R)+7)//8) for _ in range(nf)]
            for i,a in enumerate(A):
                k,z=i//8,1<<(i%8)
                for j in bits(a): rows[j][k]|=z
            rows=[int.from_bytes(row,'little') for row in rows]
            order=sorted(range(nf),key=lambda j:rows[j].bit_count())
            full=(1<<len(R))-1
            for i in neg:
                ai=A[i]
                active=[j for j in order if ai>>j&1]
                for j in pos:
                    common=ai&A[j]
                    if common.bit_count()<14: continue
                    face=full
                    for a in active:
                        if common>>a&1:
                            face &= rows[a]
                            if face.bit_count()==2: break
                    if face.bit_count()!=2: continue
                    v=tuple(f[j]*x-f[i]*y for x,y in zip(R[i],R[j]))
                    g=reduce(gcd,v)
                    B.append(tuple(x//g for x in v))
                    D.append(common|col)
        R,A=B,D
        nf+=1
    assert len(set(R))==len(R) and sum(v[0]==0 for v in R)==14+len(masks)
    return [v for v in R if v[0]]

# A phase witness works for ALL 128 switches of a signature at once.
# On a circle of circumference 2Q, the terminal sets are arcs of length Q-h,
# with palette measure half the usual length. Flipping a terminal adds Q to
# its phase. For signed phase error d, the mismatch cost is at most d on
# an even edge and max(h,d) on an odd edge. All budgets are at least h.
@lru_cache(maxsize=240000)
def expand(m,r,shift,Q):
    full=(1<<(2*Q))-1
    if r>=Q or m==full: return full
    def rot(x,d):
        d%=2*Q
        return ((x<<d)&full)|(x>>(2*Q-d))
    x=rot(m,shift-r)
    n=2*r
    width=1
    while n:
        step=min(width,n)
        x|=rot(x,step)
        width+=step
        n-=step
    return x

def circle(p,vertex):
    h,n,*L=vertex
    Q=n-2*h
    full=(1<<(2*Q))-1
    shift=[Q*(p>>j&1) for j in range(14)]
    def search(D,queue):
        while queue:
            u=queue.pop()
            for v,j in adj[u]:
                m=D[v]&expand(D[u],L[j],shift[j],Q)
                if not m: return None
                if m!=D[v]:
                    D[v]=m
                    queue.append(v)
        todo=[i for i,m in enumerate(D) if m&(m-1)]
        if not todo: return [m.bit_length()-1 for m in D]
        u=min(todo,key=lambda i:(D[i].bit_count(),-len(adj[i])))
        m=D[u]
        while m:
            t=m&-m
            child=D.copy()
            child[u]=t
            ans=search(child,[u])
            if ans is not None: return ans
            m-=t
        return None
    ans=search([1]+[full]*7,[0])
    if ans is None: return False
    for j,(u,v) in enumerate(E):
        d=(ans[v]-ans[u]-shift[j])%(2*Q)
        assert min(d,2*Q-d)<=L[j]
    return True

start=monotonic()
tot=Counter()
examples=[]
for p in sigs:
    V=vertices(p)
    outcome=Counter()
    for v in V:
        ok=circle(p,v)
        outcome[ok]+=1
        if not ok and len(examples)<6: examples.append((p,v))
    tot.update(outcome)
    print("signature",p,"h histogram",dict(Counter(v[0] for v in V)),
          "all-switch witnesses",outcome[True],"unresolved",outcome[False],
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235: break
print("total",dict(tot),"first unresolved (signature,(h,N,L...))",examples)
```
