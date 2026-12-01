```python
from math import comb
from fractions import Fraction
from itertools import permutations, product
from collections import Counter
from time import monotonic

N = 272
start = monotonic()
core = [(a,b) for a in range(3) for b in range(3,6) if (a,b) != (0,3)]
def nullity(k):
    p = list(range(6))
    def root(a):
        while p[a] != a:
            a = p[a]
        return a
    z = 0
    for e,(a,b) in enumerate(core + [(0,3)]):
        if k >> e & 1:
            a,b = root(a),root(b)
            if a == b:
                z += 1
            else:
                p[a] = b
    return z

nu = list(map(nullity,range(512)))
def cyclic(k):
    return all(nu[k ^ (1<<e)] < nu[k] for e in range(9) if k >> e & 1)
def joined(k):
    return nu[k|256] > nu[k]
perms = []
for p,q,f in product(permutations((1,2)),permutations((4,5)),range(2)):
    v = [0,*p,3,*q]
    if f:
        v = [(u+3)%6 for u in v]
    perms.append([core.index(tuple(sorted((v[a],v[b])))) for a,b in core])
canon = [min(sum(1<<p[e] for e in range(8) if k>>e&1) for p in perms)
         for k in range(256)]
valid = {'B':[k for k in range(256) if cyclic(k)],
         'X':[k for k in range(256) if cyclic(k|256)]}
valid['Z'] = valid['X']
reps = {t:sorted({canon[k] for k in ks},key=int.bit_count) for t,ks in valid.items()}
base = {(t,k):nu[k|(256 if t!='B' else 0)] for t in reps for k in reps[t]}
lower, same = {},{}
for t in reps:
    for k in reps[t]:
        a,b = Counter(),Counter()
        for u in (('B',) if t=='B' else ('B','X')):
            for h in valid[u]:
                if h&k == h:
                    a[u,canon[h]] += 1
        for h in valid[t]:
            if h!=k and h&k==h:
                b[t,canon[h]] += 1
        if t!='B':
            for h in valid['B']:
                if h&k==h and (t!='Z' or not joined(h)):
                    b['B',canon[h]] += 1
        lower[t,k],same[t,k] = a,b

width = ((N+4)*(1+(2*N+9).bit_length())+9)//8
bits = 8*width
B = 1<<bits
H = {}

def sign_at(q,a,s):
    v = q[-1]
    shift = 0
    for c in reversed(q[:-1]):
        shift += s
        v = (c<<shift)-a*v
    return (v>0)-(v<0)

def isolate(q,n,extra):
    target = (len(q)-1)//2
    prev = sign_at(q,1,0)
    assert prev
    pa,ps = 1,0
    roots = []
    for t in range(n+20):
        logpieces = (max(1,(n+4)//(3+t*t//4))-1).bit_length()+extra
        pieces = 1<<logpieces
        for b in range(1,pieces+1):
            a,s = 2*pieces-b,t+1+logpieces
            v = sign_at(q,a,s)
            if not v:
                continue
            if prev!=v:
                roots.append([Fraction(a,1<<s),Fraction(pa,1<<ps),v])
                if len(roots)==target:
                    return roots
            prev,pa,ps = v,a,s
    if prev<0 and len(roots)+1==target:
        roots.append([Fraction(0),Fraction(pa,1<<ps),1])
        return roots

def refine(q,I):
    lo,hi,sl = I
    if lo==hi:
        return
    m = (lo+hi)/2
    s = sign_at(q,m.numerator,m.denominator.bit_length()-1)
    if s==0:
        I[:] = [m,m,0]
    elif s==sl:
        I[0] = m
    else:
        I[1] = m

def strictly_farther(q,I,p,J):
    for _ in range(72):
        if I[0]>=J[1] and not (I[0]==I[1]==J[0]==J[1]):
            return True
        if I[1]<=J[0]:
            return False
        refine(q,I)
        refine(p,J)
    return None

old = None
ordered, tight = [],[]
for i in range(N+1):
    moments = {}
    weights = [comb(i,j)*(-1 if (i-j)%2 else 1) for j in range(i)]
    for u in ('B','X'):
        for h in reps[u]:
            v0 = v1 = 0
            for j in range(i):
                if not (j+base[u,h]):
                    continue
                l = i-j
                v = weights[j]*H[u,h,j]
                if u=='X':
                    v <<= l
                v0 += v
                v1 += v << (bits*l)
            moments[u,h] = v0,v1

    for t in ('B','X','Z'):
        if t=='Z' and i==0:
            continue
        for k in reps[t]:
            b0 = base[t,k]
            R = i+b0
            if R==0:
                H[t,k,i] = 1
                continue
            y = (1-(1<<(bits*R)))*(-1 if R%2==0 else 1)
            for (u,h),c in lower[t,k].items():
                e = b0-base[u,h]
                v0,v1 = moments[u,h]
                y += (-c if e%2==0 else c)*(v0-(v1 << (bits*(e+1))))
            for (u,h),c in same[t,k].items():
                if i+base[u,h]:
                    e = b0-base[u,h]
                    assert e>0
                    v = H[u,h,i]
                    y += (-c if e%2==0 else c)*(v-(v << (bits*(e+1))))
            value,rem = divmod(y,1-B)
            assert rem==0 and value>0
            H[t,k,i] = value
        if t=='Z' and i>1:
            for k in reps[t]:
                del H[t,k,i-1]
    if i<4:
        continue
    raw = H['Z',255,i].to_bytes(width*(i+4),'little')
    h = [int.from_bytes(raw[j:j+width],'little') for j in range(0,len(raw),width)]
    assert h==h[::-1] and h[0]==20*2**i-6 and min(h)>0
    if i==4:
        assert h[:4]==[314,36809,467680,1491885]
    if (i+3)%2:
        q = [h[0]]
        for c in h[1:-1]:
            q.append(c-q[-1])
        assert q[-1]==h[-1]
    else:
        q = h
    assert q==q[::-1] and len(q)%2==1
    roots = next((v for extra in range(4) if (v:=isolate(q,i,extra)) is not None),None)
    if roots is None:
        print("root isolation unresolved:",i,"H ascending:",h,flush=True)
        break

    if old is not None:
        p,S = old
        # Order the positive magnitudes of roots in (-1,0), largest first.
        both = []
        if len(roots)==len(S):
            for J,I in zip(S,roots):
                both.extend([(p,J),(q,I)])
        else:
            assert len(roots)==len(S)+1
            for I,J in zip(roots,S):
                both.extend([(q,I),(p,J)])
            both.append((q,roots[-1]))
        ok = all(strictly_farther(f,I,g,J) is True
                 for (f,I),(g,J) in zip(both,both[1:]))
        if not ok and len(ordered)==i-5:
            print("first uncertified consecutive interlacing:",i-1,i,flush=True)
        if ok:
            ordered.append(i)
    old = q,roots

    I = roots[-1]
    a,b = Fraction(1,1<<(i+3)),Fraction(1,1<<(i+2))
    for _ in range(20):
        if a<=I[0]<=I[1]<=b or I[0]>=b or I[1]<=a:
            break
        refine(q,I)
    if a<=I[0]<=I[1]<=b and sign_at(q,1,i+3) and sign_at(q,1,i+2):
        tight.append(i)

    if i in (4,64,128,192,224,256,N) or monotonic()-start>250:
        print("n",i,"certified simple negative roots",i+3,
              "consecutive interlacings",len(ordered),"closest-root bounds",len(tight),
              "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>250 or i==N:
        print("exact negative-root certificates: every n=4..",i,
              "; missing interlacing:",sorted(set(range(5,i+1))-set(ordered)),
              "; missing dyadic band:",sorted(set(range(4,i+1))-set(tight)),flush=True)
        break
```
