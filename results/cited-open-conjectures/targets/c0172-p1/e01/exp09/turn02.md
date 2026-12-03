```python
from sector_sweep_14 import *
from time import monotonic
from fractions import Fraction

# A run that returns a witness still checks it on the assembled simple graph.
# For the closing step, index rows by the *whole* required right signature.
@lru_cache(None)
def ending(v,s):
    return tuple(i for i,row in enumerate(T[v].rows) if row[1]==s)

@lru_cache(None)
def lastrows(u,r,v,s):
    k=degreq(u,v)
    out={}
    for i in ending(v,s):
        l,_,h,_=T[v].rows[i]
        if matches(r,l,k):
            out.setdefault(h,i)
    return tuple(out.values())

@lru_cache(None)
def starts(v):
    return tuple(sorted((s for s in T[v].right if canonical(s)),
                        key=lambda s:(-sum(m.bit_count() for m in s[2:]),
                                      -T[v].right[s],s)))

@lru_cache(None)
def loss(u,v):
    a,b,c,d,e,f=pressure(u,v)
    return min(Fraction(a,b),Fraction(c,d)),1-Fraction(e,f)

def solve2(base,p):
    n=len(base)*p
    assert n>=3 and all(legal(base[i-1],s) for i,s in enumerate(base))
    j=max(range(len(base)),key=lambda i:loss(base[i-1],base[i]))
    w=(base[j:]+base[:j])*p
    for start in starts(w[-1]):
        dead=set()
        def visit(i,r,h):
            u,v=w[i-1],w[i]
            if i==n-1:
                return next(((z,) for z in lastrows(u,r,v,start)
                             if (h|T[v].rows[z][2]).bit_count()>=3),None)
            key=i,r,h
            if key not in dead:
                for z in options(u,r,v):
                    _,rr,hh,_=T[v].rows[z]
                    path=visit(i+1,rr,h|hh)
                    if path is not None:
                        return (z,)+path
                dead.add(key)
            return None
        ids=visit(0,start,0)
        if ids is not None:
            return buildcheck(w,ids)
    return None

def excluded(f,w,n):
    if f=='interrupted':
        return all(s==gap for s in w) or (n%4==0 and all(s in Q for s in w))
    return skip(f,w,n)

def necklaces(alphabet,m):
    def extend(w):
        if len(w)==m:
            if legal(w[-1],w[0]) and all(w<=w[i:]+w[:i] for i in range(1,m)):
                yield w
        else:
            for v in alphabet:
                if not w or (v>=w[0] and legal(w[-1],v)):
                    yield from extend(w+(v,))
    yield from extend(())

def rankword(w):
    scores=[loss(w[i-1],v) for i,v in enumerate(w)]
    return (sum(x for x,y in scores),sum(y for x,y in scores))

def run():
    # Bound each family separately so a large alphabet cannot starve the others.
    for f,alphabet in families.items():
        end=monotonic()+62
        count=Counter()
        worst={}
        complete=[]
        maxorder=0
        scored={}
        for m in (3,4,5):
            words=[w for w in necklaces(alphabet,m) if not excluded(f,w,m)]
            words.sort(key=rankword,reverse=True)
            scored[m]=words
            done=0
            for w in words:
                if monotonic()>end: break
                ans=solve2(w,1)
                if ans is None:
                    print('NO CLOSED STATE',f,w,1,flush=True)
                    return
                count[m,1]+=1; done+=1
                if m not in worst:
                    worst[m]=(w,ans)
                maxorder=max(maxorder,ans[0])
            complete.append((m,done,len(words)))
            if monotonic()>end: break
            # Explicitly close powers, rather than presuming a closed half-state.
            for w in words[:20]:
                for p in (2,3,7):
                    if excluded(f,w,m*p) or monotonic()>end: continue
                    ans=solve2(w,p)
                    if ans is None:
                        print('NO CLOSED STATE',f,w,p,flush=True)
                        return
                    count[m,p]+=1
                    maxorder=max(maxorder,ans[0])
        print(f,'base lengths: (m,checked,eligible)',complete,
              'checked by (m,exponent)',sorted(count.items()),
              'largest graph order',maxorder,'first by pressure',worst,flush=True)
run()
```
