```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def bitmap(it):
    return sum(1<<i for i in it)

@lru_cache(maxsize=180000)
def valid(sig,closed):
    n=len(sig)+5
    N=[(1<<((i+1)%5))|(1<<((i-1)%5)) for i in range(5)]+list(sig)
    for i,s in enumerate(sig,5):
        for j in bits(s): N[j]|=1<<i
        if i>5:
            N[i-1]|=1<<i
            N[i]|=1<<(i-1)
    if closed:
        N[5]|=1<<(n-1)
        N[-1]|=32
    def ext(v,F,k):
        S=N[v]&F
        if k==5: return bool(S)
        F&=~N[v]
        return any(ext(w,F,k+1) for w in bits(S))
    return not any(ext(v,((1<<n)-1)^(1<<v),1) for v in range(n))

def holes(h,edge,p,cap):
    start=monotonic()
    rows=[(i,(i+2)%5) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    A=[bitmap(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    d=len(rows); ground=(1<<d)-1
    a,b=A[edge],A[(edge+1)%5]
    V=[s for z in combinations(range(d+p),3) if (s:=bitmap(z))&a and s&b and s not in (a,b)]
    V.sort(key=lambda x:(x>>d,x&ground))
    tlist=sorted(set(x&ground for x in V)-set(A))
    idx={t:i for i,t in enumerate(tlist)}
    typ=[1<<idx[x&ground] if x&ground in idx else 0 for x in V]
    sig=[bitmap(i for i,t in enumerate(A) if not t&x) for x in V]
    adj=[bitmap(j for j,y in enumerate(V) if not x&y) for x in V]
    pool=[(x>>d).bit_length() for x in V]
    avail=[bitmap(i for i,u in enumerate(pool) if u<=j+1) for j in range(p+1)]
    supports={}; counts=Counter()
    full=(1<<len(V))-1
    calls=0
    def dfs(P,F,S,q,ss):
        nonlocal calls
        calls+=1
        if calls%8192==0 and monotonic()-start>cap: raise TimeoutError
        v=P[-1]; first=P[0]
        cand=F&adj[v]&avail[q]
        if len(P)>=3:
            for w in bits(cand&adj[first]):
                if P[1]>=w or not valid(ss+(sig[w],),True): continue
                m=S|typ[w]; j=max(q,pool[w]); k=len(P)+1
                counts[k]+=1
                if m not in supports or j<supports[m][0]:
                    supports[m]=(j,tuple(V[i] for i in P+(w,)))
            cand&=~adj[first]
        if len(P)==5: return
        nf=F&~(adj[v] if v!=first else 0)
        for w in bits(cand):
            z=ss+(sig[w],)
            if valid(z,False):
                dfs(P+(w,),nf&~(1<<w),S|typ[w],max(q,pool[w]),z)
    try:
        # To avoid losing orbit representatives when symmetry-breaking on
        # first vertex and direction, use all anonymous labels here; the
        # canonical-generation restrictions are only used for p<=1.
        if p>1:
            avail=[full]*(p+1)
        for i in range(len(V)):
            dfs((i,),full&~((1<<(i+1))-1),typ[i],pool[i],(sig[i],))
    except TimeoutError:
        complete=False
    else:
        complete=True
    # Truth of "some realizable hole support is present" only requires its
    # inclusion-minimal supports. Distinct vertices sharing a trace count once.
    ordered=sorted(supports,key=int.bit_count)
    kept=[]
    for s in ordered:
        if not any(t&s==t for t in kept):
            kept.append(s)
    sample=next((supports[s][1] for s in kept),None)
    if sample:
        W=list(dict.fromkeys(A+list(sample)))
        assert all((not sample[i]&sample[j])==(j==i+1 or (i==0 and j==len(sample)-1))
                   for i,j in combinations(range(len(sample)),2))
        N=[bitmap(j for j,y in enumerate(W) if not x&y) for x in W]
        def ext(v,F,k):
            if k==5: return bool(F&N[v])
            return any(ext(w,F&~N[v],k+1) for w in bits(F&N[v]))
        assert not any(ext(i,((1<<len(W))-1)^(1<<i),1) for i in range(len(W)))
    print('h,edge,p',h,edge,p,'complete',complete,'holes',dict(counts),
          'minimal supports',dict(Counter(map(int.bit_count,kept))),
          'example',sample,'sec',round(monotonic()-start,2),flush=True)

for h in (2,1,0):
    for p in (0,1,2):
        holes(h,0,p,14)
```

