```python
from math import comb, gcd, log2
from time import monotonic
from collections import Counter
import base64, zlib, hashlib
import numpy as np

def enlarge(old,a,y):
    g,b,c = old
    if not a:
        return old,(1,0,1),(0,0)
    if not g:
        return (a,y,0),(0,0,0),(1,0)
    h = gcd(a,g)
    A,G = a//h,g//h
    C = G*gcd(c,A*(y-b))
    B = b + (pow(A,-1,G) if G>1 else 0)*A*(y-b)
    if C:
        B %= C
    def div(x):
        if not C:
            assert x == 0
            return 0
        q,r = divmod(x,C)
        assert not r
        return q
    return (h,B,C),(G&1,div(G*(b-B))&1,div(G*c)&1),(A&1,div(A*(y-B))&1)

def image(t,s):
    i,j,k = t
    return i*(s&1)+2*((j*(s&1)^k*(s>>1))&1)

def radial(n):
    h = n//2
    tail = [None]*(h+2)
    cols = [None]*(h+1)
    E = O = (0,0,0)
    P = (0,)
    tail[h+1] = (E,O,1)
    a = comb(n,h)*(-1)**h
    for d in range(h,-1,-1):
        x = 2*d-n
        y = x*x
        l = (a,a*y,a*x,a*x*y)
        sig = (-1)**n
        cols[d] = (l,(sig*l[0],sig*l[1],-sig*l[2],-sig*l[3])) if 2*d<n else (l,)
        E,te,ue = enlarge(E,abs(a),y)
        O,to,uo = enlarge(O,abs(a*x),y)
        new = ue[0]+2*ue[1]+4*uo[0]+8*uo[1]
        Q = {image(te,s&3)+4*image(to,s>>2) for s in P}
        P = tuple(Q|{s^new for s in Q})
        tail[d] = (E,O,sum(1<<s for s in P))
        a = -a*d//(n-d+1)
    return cols,tail

def coord(lat,x,y):
    g,b,c = lat
    if not g:
        return 0 if x==y==0 else -1
    i,r = divmod(x,g)
    if r:
        return -1
    v = y-b*x
    if not c:
        return (i&1) if not v else -1
    j,r = divmod(v,g*c)
    return -1 if r else (i&1)+2*(j&1)

def member(L,v):
    E,O,P = L
    e = coord(E,*v[:2])
    if e<0:
        return False
    o = coord(O,*v[2:])
    return o>=0 and bool(P & (1<<(e+4*o)))

def determinant(L):
    E,O,P = L
    return E[0]**2*E[2]*O[0]**2*O[2]*16//P.bit_count()

def plus(v,w):
    return tuple(x+y for x,y in zip(v,w))

zero = (0,0,0,0)
def partial(cols,mask):
    v = zero
    while mask:
        b = mask & -mask
        v = plus(v,cols[b.bit_length()-1])
        mask ^= b
    return v

def bitsums(vals):
    a = np.empty(1<<len(vals), dtype=np.int64)
    a[0] = 0
    size = 1
    for v in vals:
        a[size:2*size] = a[:size]+v
        size *= 2
    return a

def setup_projection(L,cols,states):
    # Scalar congruences for the two independent rank-2 projections. Divide each
    # row by a common gcd before constructing keys. The mod-2 coupling and
    # all four integer coordinates are checked separately on every collision.
    forms = []
    for side,(g,b,c) in enumerate(L[:2]):
        for which,m in enumerate((g,g*c)):
            i = side*2
            def form(v,i=i,which=which,b=b):
                return v[i+1]-b*v[i] if which else v[i]
            z = [form(v) for v in cols]
            start = [form(v) for _,v in states]
            u = gcd(m,*z,*start)
            if not u:
                continue
            m //= u
            if m==1:
                continue
            if m==0:
                m = 2147483647  # necessary only; exact test still follows
            forms.append((m,[x//u % m for x in z],[x//u % m for x in start]))
    return forms

def transition(s,t,cols,tail,states,limit=1<<20):
    C = [v for shell in cols[s:t] for v in shell]
    K = len(C)
    N = len(states)
    if N*(1<<K)<=3000:
        out = []
        for m,v in states:
            for i in range(1<<K):
                w = plus(v,partial(C,i))
                if member(tail[t],w):
                    out.append((m | (i<<(2*s)),w))
        return out
    # Balance the prefix-list times one half against the other half.
    k = max(0,min(K,round((K-log2(N))/2)))
    if max(N*(1<<k),1<<(K-k))>limit:
        return None
    forms = setup_projection(tail[t],C,states)
    # Use up to 60 bits of exact residues as a key; additional forms are
    # optional filters. If one modulus is huge Python handles its sums.
    forms.sort(key=lambda f:-f[0].bit_length())
    keymod = 1
    sel = []
    for m,vs,ss in forms:
        if keymod*m < 1<<62:
            sel.append((m,vs,ss))
            keymod *= m
    if keymod==1 and forms:
        m,vs,ss = forms[0]
        # Coordinates modulo this full modulus, then reduce the *canonical*
        # residue to 31 bits on BOTH sides (never reduce the modulus itself).
        sel = [(m,vs,ss)]
    def sumsmod(v,m):
        if len(v)*m < 1<<62:
            return bitsums(v)%m
        a = [0]
        for x in v:
            a += [(u+x)%m for u in a]
        return np.array(a,dtype=object)
    master = np.zeros(1<<(K-k),dtype=np.int64)
    leftparts = []
    for m,vs,ss in sel:
        big = m>=1<<62
        radix = (1<<31) if big else m
        r = sumsmod(vs[k:],m)
        if big:
            r = np.asarray(r%radix,dtype=np.int64)
        master = master*radix+r
        leftparts.append((radix,m,sumsmod(vs[:k],m),ss))
    order = np.argsort(master)
    master = master[order]
    out = []
    for a,(old,v) in enumerate(states):
        want = np.zeros(1<<k,dtype=np.int64)
        for radix,m,lp,ss in leftparts:
            q = ((-ss[a]-lp)%m)%radix
            want = want*radix+np.asarray(q,dtype=np.int64)
        lo = np.searchsorted(master,want)
        ok = np.flatnonzero(master[np.minimum(lo,len(master)-1)]==want)
        hi = np.searchsorted(master,want[ok],"right")
        if sum(int(b)-int(lo[i]) for i,b in zip(ok,hi))>200000:
            return None
        for i,b in zip(ok,hi):
            for j in order[lo[i]:b]:
                word = int(i)+(int(j)<<k)
                w = plus(v,partial(C,word))
                if member(tail[t],w):
                    out.append((old | (word<<(2*s)),w))
    return out

def solve(n,s,masks,secs=40,limit=1<<20,verbose=False):
    st = monotonic()
    cols,tail = radial(n)
    flat = [v for shell in cols[:s] for v in shell]
    states = [(m,partial(flat,m)) for m in masks]
    states = [(m,v) for m,v in states if member(tail[s],v)]
    # Only the determinant *ratios* guide search. No predicted size is used
    # to reject a profile. Obtain ratios via the two projected basis changes.
    def gain(s,t):
        ans = 1
        for A,B in zip(tail[s][:2],tail[t][:2]):
            if not B[2]:
                return 1000000
            ans *= (B[0]//A[0])*((B[0]*B[2])//(A[0]*A[2]))
        return log2(ans*tail[s][2].bit_count()//tail[t][2].bit_count())
    history = []
    peak = len(states)
    while s<len(cols):
        N = len(states)
        opts = []
        for t in range(s+1,min(len(cols),s+25)+1):
            K = 2*(t-s)-(2*(t-1)==n)
            k = max(0,min(K,round((K-log2(N))/2)))
            if max(N*(1<<k),1<<(K-k))>limit:
                break
            expected = log2(N)+K-gain(s,t)
            # Select the cheapest interval ending at a sufficiently strong sieve.
            opts.append((t,expected))
            if expected<=-2:
                break
        if not opts:
            print("table limit",n,s,N,flush=True)
            break
        t = opts[-1][0] if opts[-1][1]<=-2 else min(opts,key=lambda x:x[1])[0]
        if opts[-1][1]>-2 and t==s+1 and opts[-1][0]<len(cols):
            print("weak segment",n,s,N,"reachable",[(b,round(e,1)) for b,e in opts],flush=True)
            break
        nxt = transition(s,t,cols,tail,states,limit)
        if nxt is None:
            print("collision/table limit",n,s,t,N,flush=True)
            break
        states = nxt
        history.append((t,len(states)))
        if verbose and (len(history)<=18 or len(states)>max(128,peak)):
            print("step",n,s,t,N,len(states),flush=True)
        s = t
        peak = max(peak,len(states))
        assert states and any(m==0 for m,v in states)
        if monotonic()-st>secs:
            break
    print("lattice search",n,"depth",s,"of",len(cols),"states",len(states),
          "peak",peak,"joins",len(history),"last",history[-10:],
          "seconds",round(monotonic()-st,2),flush=True)
    if s==len(cols):
        for m,v in states:
            if not m:
                continue
            S = [k for k in range(n+1) if m>>(2*min(k,n-k)+int(k>n//2))&1]
            M = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
            assert not any(M) and not any(v)
            print("HIT",n,S,M,flush=True)
    return s,states

def narrow(n,w,p,q):
    R = np.asarray([[(comb(n,d)*(-1)**k*pow(k,j,p*q))%(p*q) for j in range(4)]
                    for d in range(w) for k in (d,n-d)],dtype=np.int64)
    ok = np.ones(1<<(2*w-1),dtype=bool)
    for j in range(4):
        ok &= bitsums(R[1:,j])%(p*q)==0
    return [int(i)<<1 for i in np.flatnonzero(ok)]

enc = "c-l3>!3lx@7zWVqub?0yXn+U`3JTH<JSKQ@0O!z~2fcZ600-!-ccGvlC2#-<3JMBZKq2_h#{)WjmEjHc3~%T#^pVfd#|a}-az-|(8A{eYs*LcoXM|^mVP1TOc}*C33;C^POy|;GXe`mvV2M^Pi?t3|tWC;NZVQ%j*Rag)-G{~!KMj`n<+9lCfW`i#EY-JQseTR1q1F2Xv~YWK"
raw = zlib.decompress(base64.b85decode(enc))
assert hashlib.sha256(raw).hexdigest()=="afa4d107d9eec96820baf498471c1963d6763aef239b944241bd2c610df19b21"
for n,p,q in [(15,13,11),(19,13,11),(20,17,13)]:
    w = n-q+1
    s,states = solve(n,w,narrow(n,w,p,q))
    assert s==n//2+1 and [m for m,v in states]==[0]
solve(1353,33,[int.from_bytes(raw[i:i+9],"little") for i in range(0,len(raw),9)],65,1<<21,True)
for n in range(8224,8228):
    w = n-8219+1
    solve(n,w,narrow(n,w,8221,8219),40,1<<20,True)
```
