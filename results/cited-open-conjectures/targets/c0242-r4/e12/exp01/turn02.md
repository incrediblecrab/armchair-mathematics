```python
from math import comb, gcd
from time import monotonic
import base64, zlib
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# Radial order of the four full integer moments: 0,2,1,3.
# In each parity sector store the column lattice g*<(1,b),(0,c)>.
# The two sectors are coupled only modulo 2 in their lattice coordinates.
def enlarge(old, a, y):
    g,b,c = old
    if not a:
        return old, (1,0,1), (0,0)
    if not g:
        return (a,y,0), (0,0,0), (1,0)
    h = gcd(a,g)
    A,G = a//h, g//h
    C = G*gcd(c,A*(y-b))
    B = b + (pow(A,-1,G) if G>1 else 0)*A*(y-b)
    if C:
        B %= C
    def quotient(x):
        if not C:
            assert x == 0
            return 0
        q,r = divmod(x,C)
        assert not r
        return q
    return ((h,B,C), (G&1,quotient(G*(b-B))&1,quotient(G*c)&1),
            (A&1,quotient(A*(y-B))&1))

def image(t,s):
    i,j,k = t
    return i*(s&1) + 2*((j*(s&1) ^ k*((s>>1)&1))&1)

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
        cols[d] = (a,a*y,a*x,a*x*y)
        E,te,ue = enlarge(E,abs(a),y)
        O,to,uo = enlarge(O,abs(a*x),y)
        new = ue[0]+2*ue[1]+4*uo[0]+8*uo[1]
        Q = {image(te,s&3) + 4*image(to,s>>2) for s in P}
        P = tuple(Q | {s^new for s in Q})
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
    if e < 0:
        return False
    o = coord(O,*v[2:])
    return o >= 0 and bool(P & (1<<(e+4*o)))

def directcheck():
    import random
    rng = random.Random(1353)
    count = 0
    for n in range(7,28):
        cols,tail = radial(n)
        for d in range((n-3)//2+1):
            C = Matrix([[(-1)**k*comb(n,k)*(2*k-n)**j for k in range(d,n-d+1)]
                        for j in (0,2,1,3)])
            H = hermite_normal_form(C)
            assert H.shape==(4,4)
            inv = H.inv()
            E,O,P = tail[d]
            assert abs(H.det()) == E[0]**2*E[2]*O[0]**2*O[2]*16//P.bit_count()
            for u in C.columnspace():
                assert member(tail[d],tuple(map(int,u)))
            for _ in range(12):
                z = H*Matrix([rng.randrange(-5,6) for _ in range(4)])
                if rng.randrange(2):
                    i = rng.randrange(4)
                    z[i] += rng.choice((1,2,E[0],O[0]))
                assert member(tail[d],tuple(map(int,z))) == all(t.q==1 for t in inv*z)
                count += 1
    print("full-rank tail HNF cross-checks",count,flush=True)

def initial(n,w,p,q):
    # Independent endpoint enumeration for the narrow >8192 joins.
    R = np.asarray([[(comb(n,d)*(-1)**k*pow(k,j,p*q))%(p*q) for j in range(4)]
                    for d in range(w) for k in (d,n-d)],dtype=np.int64)
    num = 1<<(2*w-1)
    ok = np.ones(num,dtype=bool)
    for j in range(4):
        a = np.zeros(num,dtype=np.int64)
        m = 1
        for c in R[1:,j]:
            a[m:2*m] = a[:m]+c
            m *= 2
        ok &= a%(p*q)==0
    return [int(i)<<1 for i in np.flatnonzero(ok)]

def extend(n,w,masks,cap=30000):
    start = monotonic()
    cols,tail = radial(n)
    v0 = (0,0,0,0)
    sig = (-1)**n
    choices = []
    for d,l in enumerate(cols):
        r = (sig*l[0],sig*l[1],-sig*l[2],-sig*l[3])
        both = tuple(a+b for a,b in zip(l,r))
        choices.append((v0,l,r,both) if d*2!=n else (v0,l))
    states = []
    for m in masks:
        v = tuple(sum(choices[d][m>>(2*d)&3][j] for d in range(w)) for j in range(4))
        if member(tail[w],v):
            states.append((m,v))
    print("n",n,"depth",w,"joined",len(masks),"in exact tail lattice",len(states),
          "setup seconds",round(monotonic()-start,2),flush=True)
    records,peak,checked = [],len(states),0
    for d in range(w,len(cols)):
        nxt = []
        for m,v in states:
            for i,c in enumerate(choices[d]):
                u = (v[0]+c[0],v[1]+c[1],v[2]+c[2],v[3]+c[3]) if i else v
                checked += 1
                if member(tail[d+1],u):
                    nxt.append((m | (i<<(2*d)),u))
        states = nxt
        if d<w+16 or len(states)>peak:
            records.append((d+1,len(states)))
        peak = max(peak,len(states))
        if len(states)>cap or monotonic()-start>45:
            print("frontier stop",d+1,len(states),"peak",peak,"membership checks",checked,
                  "early sizes and records",records[:45],flush=True)
            return
    print("completed",n,"profiles",len(states),"peak",peak,"checks",checked,
          "early sizes and records",records[:45],flush=True)
    for m,v in states:
        if not m:
            continue
        support = [k for k in range(n+1) if
                   m>>(2*min(k,n-k)+(k>n//2))&1]
        moments = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in support) for j in range(4))
        assert not any(moments) and 0 not in support
        print("HIT",n,support,moments,flush=True)

directcheck()
enc = "c-l3>!3lx@7zWVqub?0yXn+U`3JTH<JSKQ@0O!z~2fcZ600-!-ccGvlC2#-<3JMBZKq2_h#{)WjmEjHc3~%T#^pVfd#|a}-az-|(8A{eYs*LcoXM|^mVP1TOc}*C33;C^POy|;GXe`mvV2M^Pi?t3|tWC;NZVQ%j*Rag)-G{~!KMj`n<+9lCfW`i#EY-JQseTR1q1F2Xv~YWK"
raw = zlib.decompress(base64.b85decode(enc))
import hashlib
assert hashlib.sha256(raw).hexdigest()=="afa4d107d9eec96820baf498471c1963d6763aef239b944241bd2c610df19b21"
extend(1353,33,[int.from_bytes(raw[i:i+9],"little") for i in range(0,len(raw),9)])
for n in range(8224,8228):
    w = n-8219+1
    extend(n,w,initial(n,w,8221,8219))
```
