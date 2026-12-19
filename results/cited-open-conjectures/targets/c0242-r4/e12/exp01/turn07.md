```python
from math import comb, gcd, isqrt, log
from bisect import bisect_right
from time import monotonic
from collections import Counter
import numpy as np

# At n=8225 the only surviving normalized prefix is zero through depth 79
# inclusive. Keep S_d=F(d)+F(n-d) as ternary digits. The additive sector
# must vanish in its two full integer moments. Projecting to this sector
# can exclude profiles but cannot certify a hit.
def prep(n):
    h = n//2+1
    C = []
    a = 1
    e = n%2
    for d in range(h):
        x = 2*d-n
        v = a*(x if e else 1)
        C.append((v,v*x*x))
        a = -a*(n-d)//(d+1)
    # Suffix lattice for the two exact additive integer moments.
    T = [None]*(h+1)
    g = b = c = 0
    T[h] = (g,b,c)
    for d in reversed(range(h)):
        x,y = C[d]
        if x:
            slope = y//x
            a = abs(x)
            if not g:
                g,b,c = a,slope,0
            else:
                z = gcd(a,g)
                A,G = a//z,g//z
                c = G*gcd(c,A*(slope-b))
                b += (pow(A,-1,G) if G>1 else 0)*A*(slope-b)
                if c:
                    b %= c
                g = z
        T[d] = g,b,c
    P = [p for p in range(n//2+1,n+1)
         if all(p%i for i in range(2,isqrt(p)+1))]
    cuts = sorted((n-p+1,p) for p in P)
    return C,T,cuts

def member(T,x,y):
    g,b,c = T
    if not g:
        return x==y==0
    return x%g==0 and ((y-b*x)%(g*c)==0 if c else y==b*x)

def keys(C,p,sgn):
    # Two canonical residues, packed only after coordinatewise reduction.
    out = None
    for j in (0,1):
        a = np.empty(3**len(C),dtype=np.int32)
        a[0] = 0
        h = 1
        for col in C:
            u = (sgn*col[j])%p
            a[h:2*h] = a[:h]+u
            a[2*h:3*h] = a[:h]+2*u
            h *= 3
        a %= p
        out = a*p if j==0 else out+a
    return out

def shift(keys,x,y,p):
    return ((keys//p+x)%p)*p + (keys%p+y)%p

def addword(cols,word,x,y):
    for a,b in cols:
        word,d = divmod(word,3)
        if d:
            x += d*a
            y += d*b
        if not word:
            break
    return x,y

def extend(C,T,s,t,p,states,origin,cap=30000):
    K,N = t-s,len(states)
    if N*3**K<=1500 or not p:
        if N*3**K>200000:
            return None,"terminal budget"
        out = []
        scale = 3**(s-origin)
        for word,x,y in states:
            for digit in range(3**K):
                u,v = addword(C[s:t],digit,x,y)
                if member(T[t],u,v):
                    out.append((word+digit*scale,u,v))
        return out,"direct"
    # Combine the prefix list with a (possibly empty) ternary half, and
    # preserve multiplicities on both sides of the match.
    k = max(0,min(K,round((K-log(N,3))/2)))
    if 3**(K-k)>5000000 or N*3**k>8500000:
        return None,"table budget"
    # Avoid producing a very large intermediate list solely to reject it
    # at a later prime. Such a return means unresolved, never excluded.
    if N*3**K>cap*p*p*2:
        return None,"collision budget"
    right = keys(C[s+k:t],p,1)
    order = np.argsort(right,kind="stable").astype(np.int32)
    right = right[order]
    left = keys(C[s:s+k],p,-1)
    scale = 3**(s-origin)
    out = []
    # Combine prefix queries before the binary search when the free left
    # half is short. No loop over pairs of prefix and right words.
    batch = max(1,65536//len(left))
    for j in range(0,N,batch):
        block = states[j:j+batch]
        x = np.array([(-a)%p for _,a,b in block],dtype=np.int32)[:,None]
        y = np.array([(-b)%p for _,a,b in block],dtype=np.int32)[:,None]
        want = shift(left[None,:],x,y,p).ravel()
        lo = np.searchsorted(right,want)
        ok = np.flatnonzero(right[np.minimum(lo,len(right)-1)]==want)
        hi = np.searchsorted(right,want[ok],"right")
        if int(np.sum(hi-lo[ok]))>cap*4:
            return None,"collision budget"
        for i,end in zip(ok,hi):
            z,il = divmod(int(i),len(left))
            prev,a,b = block[z]
            for ir in order[lo[i]:end]:
                digit = il+int(ir)*len(left)
                u,v = addword(C[s:t],digit,a,b)
                if member(T[t],u,v):
                    out.append((prev+digit*scale,u,v))
                    if len(out)>cap:
                        return None,"survivor budget"
    return out,"join"

def positive_prefix(states,width):
    # Number of low-order ternary digits that are zero in EVERY survivor.
    ans = width
    for word,_,_ in states:
        if word:
            a = 0
            while word%3==0:
                a += 1
                word //= 3
            ans = min(ans,a)
            if not ans:
                break
    return ans

def runs(L):
    out = []
    for a in L:
        if out and out[-1][1]+1==a:
            out[-1] = (out[-1][0],a)
        else:
            out.append((a,a))
    return out

def scan(n,start,secs):
    clock = monotonic()
    C,T,cuts = prep(n)
    h = len(C)
    if not cuts or cuts[-1][0]<h:
        cuts.append((h,0))
    ends = [t for t,_ in cuts]
    s = start
    unresolved = []
    reasons = Counter()
    peak = steps = completed = 0
    record = []
    while s<h and monotonic()-clock<secs:
        # This subsearch assumes all shells strictly before s are zero.
        # If resources run out, explicitly set aside minimum s, then test
        # minimum >=s+1 independently instead of discarding the hard case.
        origin = s
        states = [(0,0,0)]
        pos = bisect_right(ends,s)
        why = "lookahead"
        depth = s
        for t,p in cuts[pos:pos+12]:
            nxt,why = extend(C,T,depth,t,p,states,origin)
            if nxt is None:
                break
            states = nxt
            depth = t
            steps += 1
            peak = max(peak,len(states))
            assert states and sum(w==0 for w,_,_ in states)==1
            f = positive_prefix(states,depth-origin)
            if f:
                s += f
                completed += 1
                if len(record)<6 or depth-origin>=26:
                    record.append((origin,depth,len(states),f))
                break
            if depth==h:
                why = "genuine projected solution"
                break
            if monotonic()-clock>secs:
                why = "time budget"
                break
        if s==origin:
            reasons[why] += 1
            unresolved.append(s)
            s += 1
        if len(unresolved) and len(unresolved)%25==0 and s==unresolved[-1]+1:
            print("scan progress",n,"depth",s,"unresolved",len(unresolved),
                  "seconds",round(monotonic()-clock,1),flush=True)
    print("minimum-depth scan",n,"tested",start,"through",s-1,
          "excluded minima",s-start-len(unresolved),"unresolved",runs(unresolved),
          "untested",None if s==h else (s,h-1),"budget reasons",dict(reasons),
          "joins",steps,"certified advances",completed,"peak kept",peak,
          "sample (origin,end,survivors,forced)",record[:18],
          "seconds",round(monotonic()-clock,2),flush=True)
    return unresolved,s

# A separate exact, uncompressed direct enumeration of projected solutions
# checks not only counts but exactly which first occupied depths can survive.
from itertools import product
for n in (15,18,19,21):
    C,T,cuts = prep(n)
    minima = set()
    for v in product(range(3),repeat=len(C)):
        if not any(v):
            continue
        if all(sum(x*c[j] for x,c in zip(v,C))==0 for j in (0,1)):
            minima.add(next(i for i,x in enumerate(v) if x))
    left,s = scan(n,0,5)
    assert s==len(C) and set(left)==minima
    print("projected control",n,"exact feasible minima",sorted(minima),flush=True)

scan(8225,80,215)
```
