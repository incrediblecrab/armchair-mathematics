```python
from math import comb, gcd, isqrt
from time import monotonic
from collections import Counter
import base64, hashlib, zlib
import numpy as np

def enlarge(L,a,y):
    g,b,c = L
    if not a:
        return L,(1,0,1),(0,0)
    if not g:
        return (a,y,0),(0,0,0),(1,0)
    h = gcd(a,g)
    A,G = a//h,g//h
    C = G*gcd(c,A*(y-b))
    B = b+(pow(A,-1,G) if G>1 else 0)*A*(y-b)
    if C:
        B %= C
    def q(x):
        if not C:
            assert x==0
            return 0
        v,r = divmod(x,C)
        assert not r
        return v&1
    return (h,B,C),(G&1,q(G*(b-B)),q(G*c)),(A&1,q(A*(y-B)))

def image(t,s):
    i,j,k = t
    return i*(s&1)+2*((j*(s&1)^k*(s>>1))&1)

def radial(n):
    h = n//2
    tail,cols = [None]*(h+2),[None]*(h+1)
    E = O = (0,0,0)
    P = (0,)
    tail[h+1] = (E,O,1)
    a = comb(n,h)*(-1)**h
    sig = (-1)**n
    for d in range(h,-1,-1):
        x = 2*d-n
        y = x*x
        l = (a,a*y,a*x,a*x*y)
        cols[d] = (l,(sig*l[0],sig*l[1],-sig*l[2],-sig*l[3])) if d*2<n else (l,)
        E,te,ue = enlarge(E,abs(a),y)
        O,to,uo = enlarge(O,abs(a*x),y)
        b = ue[0]+2*ue[1]+4*uo[0]+8*uo[1]
        Q = {image(te,s&3)+4*image(to,s>>2) for s in P}
        P = tuple(Q|{s^b for s in Q})
        tail[d] = (E,O,sum(1<<s for s in P))
        a = -a*d//(n-d+1)
    return [v for shell in cols for v in shell],tail

def coord(L,x,y):
    g,b,c = L
    if not g:
        return 0 if x==0 and y==0 else -1
    i,r = divmod(x,g)
    if r:
        return -1
    z = y-b*x
    if not c:
        return i&1 if not z else -1
    j,r = divmod(z,g*c)
    return -1 if r else (i&1)+2*(j&1)

def member(L,v):
    E,O,P = L
    e = coord(E,*v[:2])
    if e<0:
        return False
    o = coord(O,*v[2:])
    return o>=0 and bool(P & (1<<(e+4*o)))

Z = (0,0,0,0)
def partial(C,m,v=Z):
    a,b,c,d = v
    while m:
        u = m & -m
        w,x,y,z = C[u.bit_length()-1]
        a += w
        b += x
        c += y
        d += z
        m ^= u
    return a,b,c,d

# Four independent residues in 16-bit lanes. Sums never reach 2^15
# within a lane. The guard bit detects whether to subtract p.
UNIT = sum(1<<(16*j) for j in range(4))
GUARD = np.uint64(32768*UNIT)
def pack(v,p,sgn=1):
    return np.uint64(sum(((sgn*x)%p)<<(16*j) for j,x in enumerate(v)))
def add(x,y,p):
    z = np.add(x,y,dtype=np.uint64)
    flags = np.right_shift((z+np.uint64((32768-p)*UNIT))&GUARD,np.uint64(15))
    return z-flags*np.uint64(p)
def table(C,p,sgn=1):
    a = np.empty(1<<len(C),dtype=np.uint64)
    a[0] = 0
    size = 1
    for v in C:
        a[size:2*size] = add(a[:size],pack(v,p,sgn),p)
        size *= 2
    return a
def direct(C,L,s,states):
    return [(m | (i<<(2*s)),u) for m,v in states for i in range(1<<len(C))
            if member(L,u:=partial(C,i,v))]

def primejoin(n,s,t,p,flat,tail,states,max_queries):
    C = flat[2*s:min(2*t,n+1)]
    K,N = len(C),len(states)
    if (1<<K)*N<=5000:
        return direct(C,tail[t],s,states)
    h = min(22,K,(K+(N-1).bit_length()+1)//2)
    query_count = N*(1<<(K-h))
    if query_count>max_queries:
        print("budget barrier",n,"depths",s,t,"p",p,"states",N,
              "master",1<<h,"queries",query_count,flush=True)
        return None
    master = table(C[:h],p)
    order = np.argsort(master,kind="stable").astype(np.int32)
    master = master[order]
    inner = min(K-h,16)
    right = table(C[h:h+inner],p,-1)
    outer = table(C[h+inner:],p,-1)
    out = []
    collisions = 0
    for m,v in states:
        # Sort the queries to use a monotone binary search on the master.
        targets = add(outer,pack(v,p,-1),p)
        for j,target in enumerate(targets):
            w = add(right,target,p)
            ix = np.argsort(w,kind="stable")
            w = w[ix]
            lo = np.searchsorted(master,w)
            ok = np.flatnonzero(master[np.minimum(lo,len(master)-1)]==w)
            hi = np.searchsorted(master,w[ok],"right")
            for z,end in zip(ok,hi):
                b = (int(ix[z])+(j<<inner))<<h
                for a in order[lo[z]:end]:
                    collisions += 1
                    digit = b+int(a)
                    u = partial(C,digit,v)
                    if member(tail[t],u):
                        out.append((m|(digit<<(2*s)),u))
    if t-s>=18:
        print("wide prime join",n,s,t,p,"queries",query_count,"collisions",
              collisions,"tail survivors",len(out),flush=True)
    return out

def primes(a,b):
    return [p for p in range(a,b) if p>=2 and all(p%d for d in range(2,isqrt(p)+1))]
def check(n,states,depth):
    assert states and len({m for m,v in states})==len(states)
    assert sum(m==0 for m,v in states)==1
    if depth==n//2+1:
        for m,v in states:
            assert v==Z
            if m:
                S = [k for k in range(n+1) if m>>(2*min(k,n-k)+(k>n//2))&1]
                M = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
                assert not any(M) and 0 not in S
                print("HIT",n,"support",S,"integer moments",M,flush=True)

def solve(n,s,masks,secs,max_queries):
    start = monotonic()
    flat,tail = radial(n)
    states = [(m,v) for m in masks if member(tail[s],v:=partial(flat,m))]
    h = n//2+1
    peak = len(states)
    history = [(s,len(states))]
    for p in reversed(primes(n//2+1,n-s+1)):
        t = n-p+1
        assert s<t<=h
        nxt = primejoin(n,s,t,p,flat,tail,states,max_queries)
        if nxt is None:
            break
        s,states = t,nxt
        check(n,states,s)
        history.append((s,len(states)))
        peak = max(peak,len(states))
        if monotonic()-start>secs:
            break
    else:
        if s<h:
            C = flat[2*s:]
            if len(states)*(1<<len(C))<=500000:
                states = direct(C,tail[h],s,states)
                s = h
                history.append((s,len(states)))
            else:
                print("terminal interval not visited",n,s,h,flush=True)
    check(n,states,s)
    print("result",n,"depth",s,"of",h,"states",len(states),"peak",peak,
          "steps",len(history)-1,"last",history[-9:],"seconds",round(monotonic()-start,2),
          flush=True)
    if s<h and len(states)<=64:
        for m,v in states[:4]:
            # Run lengths of the two edge words, in increasing depth.
            from itertools import groupby
            runs = [tuple((a,sum(1 for _ in g)) for a,g in
                          groupby((m>>(2*i+j))&1 for i in range(s))) for j in range(2)]
            print("edge mask",n,s,hex(m) if max(map(len,runs))>10 else runs,flush=True)
    return s,states

def narrow(n,w,p,q):
    # Independent exhaustive enumeration with the original integer columns.
    A = [[((-1)**k*comb(n,d)*pow(k,j,p*q))%(p*q) for j in range(4)]
         for d in range(w) for k in (d,n-d)]
    ok = np.ones(1<<(len(A)-1),dtype=bool)
    for j in range(4):
        a = np.empty(len(ok),dtype=np.int64)
        a[0] = 0
        k = 1
        for v in A[1:]:
            a[k:2*k] = a[:k]+v[j]
            k *= 2
        ok &= a%(p*q)==0
    return [2*int(i) for i in np.flatnonzero(ok)]

rng = np.random.default_rng(1327)
for p in (13,1129,8191,8221):
    a = rng.integers(0,p,size=(500,4)).tolist()
    b = rng.integers(0,p,size=(500,4)).tolist()
    got = add(np.array([pack(v,p) for v in a]),np.array([pack(v,p) for v in b]),p)
    assert all(int(x)==int(pack(tuple(i+j for i,j in zip(u,v)),p))
               for x,u,v in zip(got,a,b))
# Compare the actual batched MITM, including duplicate keys, to direct search.
for n,s,p in ((39,3,29),(43,7,29),(47,11,29)):
    flat,tail = radial(n)
    t = n-p+1
    seeds = [(m,partial(flat,m)) for m in (0,2,6)]
    A = primejoin(n,s,t,p,flat,tail,seeds,1<<20)
    B = direct(flat[2*s:2*t],tail[t],s,seeds)
    assert sorted(A)==sorted(B)
    print("batched cross-check",n,s,t,len(A),flush=True)

enc = "c-l3>!3lx@7zWVqub?0yXn+U`3JTH<JSKQ@0O!z~2fcZ600-!-ccGvlC2#-<3JMBZKq2_h#{)WjmEjHc3~%T#^pVfd#|a}-az-|(8A{eYs*LcoXM|^mVP1TOc}*C33;C^POy|;GXe`mvV2M^Pi?t3|tWC;NZVQ%j*Rag)-G{~!KMj`n<+9lCfW`i#EY-JQseTR1q1F2Xv~YWK"
raw = zlib.decompress(base64.b85decode(enc))
assert hashlib.sha256(raw).hexdigest()=="afa4d107d9eec96820baf498471c1963d6763aef239b944241bd2c610df19b21"
solve(1353,33,[int.from_bytes(raw[i:i+9],"little") for i in range(0,len(raw),9)],135,1<<26)
for n in (8226,8227,8224,8225):
    w = n-8219+1
    solve(n,w,narrow(n,w,8221,8219),24,1<<24)
```
