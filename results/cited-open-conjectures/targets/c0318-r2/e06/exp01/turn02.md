```python
from functools import cache
from math import comb, prod
from collections import Counter
from time import monotonic

def C(r):
    return comb(2*r,r)//(r+1)

def W(m,t):
    return (t+1)*comb(2*m+t-1,m-1)//(2*m+t-1)

def IE(m,t):
    return sum((-1)**j*comb(t-j,j)*C(m+t-1-j) for j in range(t//2+1))

def coeff(k,m0,t):
    p = [t+1]
    for s in range(1,k-2):
        a,b = (2*m0+s-1,2) if s<t else (m0+s+1,1)
        p = [a*v+b*u for v,u in zip(p+[0],[0]+p)]
    return p

def bits(x):
    while x:
        b = x&-x
        yield b.bit_length()-1
        x ^= b

def setup(k):
    ch = [(i,j) for i in range(k) for j in range(i+2,k)]
    cb = {c:1<<h for h,c in enumerate(ch)}
    @cache
    def gen(i,j):
        if j-i<=1:
            return (0,)
        return tuple(a|b|cb.get((i,s),0)|cb.get((s,j),0)
                     for s in range(i+1,j) for a in gen(i,s) for b in gen(s,j))
    traces = gen(0,k)
    assert len(set(traces))==len(traces)==C(k-1)
    T = lambda a:k-1-a.bit_count()
    for a in traces:
        assert T(a)==k-1-len({u for h in bits(a) for u in range(ch[h][0]+1,ch[h][1])})
    star = Counter(T(a) for a in traces if a&cb[0,2])
    hist = Counter(map(T,traces))
    for m in set(range(1,21))|{31,100}:
        vals = {t:W(m,t) for t in hist}
        assert all(w==IE(m,t) for t,w in vals.items())
        assert sum(hist[t]*vals[t] for t in hist)==C(m+k-2)
        assert sum(star[t]*vals[t] for t in star)==C(m+k-3)
    # A clique containing a singleton trace is contained in that ear star.
    assert {ch[a.bit_length()-1] for a in traces if a.bit_count()==1}=={
        (i,i+2) for i in range(k-2)}
    for e in [(i,i+2) for i in range(k-2)]:
        assert Counter(T(a) for a in traces if a&cb[e])==star
    masks = [a for a in traces if a.bit_count()>=2]
    def incidence(seq):
        ar = [bytearray((len(seq)+7)//8) for _ in ch]
        for i,a in enumerate(seq):
            for h in bits(a):
                ar[h][i//8] |= 1<<(i%8)
        return [int.from_bytes(b,"little") for b in ar]
    def hood(a,inc):
        u=0
        for h in bits(a):
            u |= inc[h]
        return u
    inc = incidence(masks)
    masks.sort(key=lambda a:(-hood(a,inc).bit_count(),a))
    inc = incidence(masks)
    adj = [hood(a,inc)^(1<<i) for i,a in enumerate(masks)]
    return ch,masks,[T(a) for a in masks],star,adj

def decide(adj,w,bound,deadline):
    N = len(adj)
    calls = colors = 0
    def solve(P,target,path):
        nonlocal calls,colors
        calls+=1
        if monotonic()>deadline:
            raise TimeoutError
        if target<0:
            return path
        rem=P
        residual=w.copy()
        budget=target
        while rem:
            colors+=1
            if colors%1024==0 and monotonic()>deadline:
                raise TimeoutError
            free=rem
            group=[]
            while free:
                b=free&-free
                i=b.bit_length()-1
                group.append(i)
                free ^= b
                free &= ~adj[i]
            cost=min(residual[i] for i in group)
            if cost>budget:
                break
            budget-=cost
            for i in group:
                residual[i]-=cost
                if residual[i]==0:
                    rem ^= 1<<i
        while rem:
            i=rem.bit_length()-1
            b=1<<i
            rem^=b
            P^=b
            found=solve(P&adj[i],target-w[i],path+(i,))
            if found is not None:
                return found
        return None
    try:
        witness=solve((1<<N)-1,bound,())
        return ("EXACT" if witness is None else "EXCESS"),witness,calls,colors
    except TimeoutError:
        return "TIMEOUT",None,calls,colors

def run(k,deadline):
    s=monotonic()
    ch,A,ts,sh,adj=setup(k)
    print("setup k",k,"nonempty",C(k-1)-1,"nonsingleton",len(A),
          "ear star t-histogram",sorted(sh.items()),"seconds",round(monotonic()-s,2),flush=True)
    m0=15-k
    pp={t:coeff(k,m0,t) for t in range(1,k-1)}
    for m in (m0,m0+1,m0+7,m0+30):
        D=2*prod(m+s+1 for s in range(1,k-2))
        assert all(C(m)*sum(v*(m-m0)**j for j,v in enumerate(p))==D*W(m,t)
                   for t,p in pp.items())
    vs=range(1,k-1)
    jobs=[("n15",{t:W(m0,t) for t in vs}),("limit",{t:(t+1)*2**t for t in vs})]
    jobs += [(f"coef{j}",{t:pp[t][j] for t in vs}) for j in range(1,k-3)]
    passed=[]
    for tag,d in jobs:
        s=monotonic()
        if deadline-s<1:
            break
        w=[d[t] for t in ts]
        bound=sum(sh[t]*d[t] for t in sh)
        assert tag!="limit" or bound==4**(k-2)
        assert tag!="n15" or bound==208012
        status,I,calls,colors=decide(adj,w,bound,min(deadline,s+(21 if k==10 else 30)))
        print(k,tag,status,bound,"nodes",calls,"layers",colors,"sec",round(monotonic()-s,3),flush=True)
        if status=="EXACT":
            passed.append(tag)
        if I is not None:
            assert sum(w[i] for i in I)>bound
            assert all(A[i]&A[j] for h,i in enumerate(I) for j in I[:h])
            hh=Counter(ts[i] for i in I)
            print("excess on objective",tag,"hist",sorted(hh.items()),flush=True)
            sizes=list(range(15,301))+[k+(1<<j) for j in range(9,17)]
            for n in sizes:
                size=sum(ct*W(n-k,t) for t,ct in hh.items())
                if size>C(n-3):
                    print("COUNTEREXAMPLE",k,n,size,C(n-3),
                          [[ch[h] for h in bits(A[i])] for i in I],flush=True)
                    return True
        if tag.startswith("coef") and status=="TIMEOUT":
            break
    if len(passed)==len(jobs):
        print("ALL n>=15 AND LIMIT CERTIFIED k",k,flush=True)
    return False

end=monotonic()+272
for k in (10,11):
    if monotonic()>end-2 or run(k,end):
        break
```
