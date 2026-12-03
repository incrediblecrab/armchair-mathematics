```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import factorial
from time import monotonic

# Does cancellation already occur within every dangerous allocation, or
# do different allocations have to cancel each other in the full polynomial?
# At q=2p the uniform allocation is harmless by two disjoint p-blocks.
# Every remaining dangerous allocation can be tested in characteristic p.
def experiment(p, q, budget):
    start = monotonic()
    g = (p-1)*q//2
    s = (p-1)//2
    def vp(x):
        a = 0
        while x % p == 0:
            x //= p
            a += 1
        return a
    def unit(x):
        return x//p**vp(x) % p
    f = [vp(factorial(k)) for k in range(g+1)]
    v = [0]+[vp(k) for k in range(1,2*g+q+1)]
    @cache
    def upper(j,h):
        if j==q:
            return f[g-h]
        return max(f[k]+v[j+1+2*(h+k)]+upper(j+1,h+k)
                   for k in range(g-h+1))
    candidates = []
    def walk(w,h,score,run):
        j = len(w)
        if score+upper(j,h)<=q:
            return
        if j==q:
            k0 = g-h
            assert score+f[k0]==q+1
            L = [j+2*sum(w[:j]) for j in range(1,q+1)]
            den = factorial(k0)
            for k,l in zip(w,L):
                den *= factorial(k)*l
            c = pow(-3,g-k0,p)*pow(2**g*unit(den),-1,p) % p
            candidates.append((w,k0,c))
            return
        for k in range(g-h+1):
            rr = run+1 if k==s else 0
            walk(w+(k,),h+k,score+f[k]+v[j+1+2*(h+k)]-(rr==p),rr%p)
    walk((),0,0,0)
    # A nonuniform raw profile cannot attain q+2. Thus each retained word
    # really has raw score q+1 and no complete uniform p-block.
    for w,k0,c in candidates:
        assert f[k0]+sum(f[k]+v[j+2*sum(w[:j])]
                         for j,k in enumerate(w,1))==q+1
    print("p,q,g; surviving words; distinct k0:",
          p,q,g,len(candidates),dict(Counter(k0 for w,k0,c in candidates)),flush=True)

    # Work in F_p[t]/(t^2-d). An extension-field value is an exact
    # polynomial nonvanishing certificate, not a certificate for D_g.
    d = next(k for k in range(2,p) if pow(k,(p-1)//2,p)==p-1)
    K = p*p
    add = [[(i%p+j%p)%p+p*((i//p+j//p)%p) for j in range(K)] for i in range(K)]
    mul = [[(i%p*(j%p)+d*(i//p)*(j//p))%p+
            p*((i%p*(j//p)+i//p*(j%p))%p) for j in range(K)] for i in range(K)]
    def power(x,n):
        r=1
        while n:
            if n&1:
                r=mul[r][x]
            n//=2
            x=mul[x][x]
        return r
    @cache
    def merge(state,k):
        cnt=Counter(state)
        out=[]
        for a,b in combinations_with_replacement(cnt,2):
            c=(cnt[a]*(cnt[a]-1)//2 if a==b else cnt[a]*cnt[b])%p
            z=add[a][b]
            coeff=mul[c][mul[z][power(mul[mul[a][b]][z],k)]]
            if not coeff:
                continue
            t=list(state)
            t.remove(a)
            t.remove(b)
            t.append(z)
            out.append((tuple(sorted(t)),coeff))
        return out
    trie={}
    for idx,(w,_,_) in enumerate(candidates):
        node=trie
        for k in w:
            node=node.setdefault(k,{})
        node["i"]=idx
    class Limit(Exception):
        pass
    def ev(node,states,out):
        if monotonic()-start>budget:
            raise Limit
        if not states:
            return
        if "i" in node:
            assert len(states)==1
            ((root,),value),=states.items()
            idx=node["i"]
            _,k0,c=candidates[idx]
            out[idx]=mul[c][mul[value][power(root,3*k0)]]
            return
        for k,child in node.items():
            dest={}
            for st,coeff in states.items():
                for t,z in merge(st,k):
                    dest[t]=add[dest.get(t,0)][mul[coeff][z]]
            ev(child,{t:z for t,z in dest.items() if z},out)
    tests = []
    n=q+1
    for basis in [(1,p,1+p,2+p),(1,2,3,4),(1,p,2+p,1+2*p),
                  (1,1+p,1+2*p,2+2*p)]:
        counts=[n//4+(i<n%4) for i in range(4)]
        tests.append(tuple(sorted(x for x,m in zip(basis,counts) for _ in range(m))))
    try:
        for st in tests:
            out={}
            ev(trie,{st:1},out)
            nonzero=sorted((idx,z) for idx,z in out.items() if z)
            total=0
            for _,z in nonzero:
                total=add[total][z]
            print("extension d, encoded leaf weights, nonzero words, weighted sum:",
                  d,st,len(nonzero),total,flush=True)
            assert total==0
            if nonzero:
                for idx,z in nonzero[:8]:
                    w,k0,c=candidates[idx]
                    print("  (k1,...,kq), k0, weighted leading residue:",w,k0,z,flush=True)
                break
    except Limit:
        print("incomplete evaluation: time budget",flush=True)
    finally:
        merge.cache_clear()
        upper.cache_clear()

experiment(5,10,75)
experiment(5,11,75)
experiment(7,14,125)
```
