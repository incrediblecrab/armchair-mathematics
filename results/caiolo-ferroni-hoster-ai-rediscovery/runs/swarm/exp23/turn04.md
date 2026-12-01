```python
from math import comb
from fractions import Fraction as Fr
from functools import cache
from time import monotonic

K = 90
start = monotonic()

@cache
def Q(m):
    return tuple((-1)**i * comb(m-i,i) for i in range(m//2+1))

C = {(0,0):(1,)}
for h in range(1,K+2):
    out = [0]*(h//2+1)
    for g in range(1,h+1):
        w = (-1)**(g+1)*comb(h,g)
        for i,c in enumerate(Q(g)):
            for j,z in enumerate(C[h-g,0]):
                out[i+j] += w*c*z
    C[h,0] = tuple(out)
    for b in range(1,h//2+1):
        l = h-2*b
        f,g = (0,)+C[l,b-1], C[l+1,b-1]
        C[l,b] = tuple(v-(g[i] if i<len(g) else 0) for i,v in enumerate(f))

def step(P,marked):
    R = {} if marked else P.copy()
    for (l,b),c in P.items():
        h = l+2*b
        if h<=K:
            p = (l+1,b)
            R[p] = R.get(p,0)+2*c
        if h<K:
            p = (l+2,b)
            R[p] = R.get(p,0)+c
            if marked:
                p = (l,b+1)
                R[p] = R.get(p,0)-c
    return R

def rows(k,Ps):
    d = (k+1)//2
    W = {}
    for (l,b),f in C.items():
        m = k+1-l-2*b
        if m>=0:
            out = [0]*(d+1)
            for i,c in enumerate(Q(m)):
                w = (-1)**m*c
                for j,v in enumerate(f):
                    out[i+j] += w*v
            W[l,b] = out
    R = []
    for j,P in enumerate(Ps):
        out = [0]*(d+1)
        for p,w in P.items():
            f = W.get(p)
            if f:
                for i,z in enumerate(f):
                    out[i] += w*z
        assert all(z>0 and z%(1<<j)==0 for z in out)
        R.append(tuple(z>>j for z in out))
    return R

def sign(f,y):
    p = y.numerator
    e = y.denominator.bit_length()-1
    v = f[-1]
    for i,c in enumerate(reversed(f[:-1]),1):
        v = (c<<(i*e))-p*v
    return (v>0)-(v<0)

def mesh(k,bits):
    return (Fr((1<<bits)+i,1<<bits)*Fr(2)**e
            for e in range(-k-8,3*k.bit_length()+7) for i in range(1<<bits))

def bounds(k,B):
    for bits in (3,6):
        pts = [Fr(0)]
        for y in mesh(k,bits):
            if all(sign(f,y)==(-1)**len(pts) for f in B):
                pts.append(y)
                if len(pts)==len(B[0]):
                    return pts
    raise ArithmeticError(("no common grid",k))

def refine(f,l,r,initial,n):
    for _ in range(n):
        if l==r:
            break
        m = (l+r)/2
        s = sign(f,m)
        if not s:
            return m,m
        if s==initial:
            l=m
        else:
            r=m
    return l,r

def derivative(f):
    return tuple(i*c for i,c in enumerate(f) if i)

def study(k,B,prev):
    d = len(B[0])-1
    pts = bounds(k,[B[0],B[-1],*B[1:-1]])
    fs = {"D_uniform":derivative(B[0]),"D_all_marked":derivative(B[-1]),
          "D_sum":derivative(tuple(a+b for a,b in zip(B[0],B[-1])))}
    if prev:
        fs.update({"k-2_uniform":prev[0],"k-2_middle":prev[len(prev)//2],
                   "k-2_all_marked":prev[-1]})
    ok = set(fs)
    horizontal = True
    contrary = None
    for i in range(d):
        sg = (-1)**i
        br = [refine(f,pts[i],pts[i+1],sg,10) for f in B]
        for j in range(k):
            l,r = br[j]
            L,R = br[j+1]
            for _ in range(8):
                if r<L or R<l:
                    break
                l,r = refine(B[j],l,r,sg,4)
                L,R = refine(B[j+1],L,R,sg,4)
            br[j],br[j+1] = (l,r),(L,R)
            if not r<L:
                horizontal = False
                if contrary is None:
                    contrary = (i+1,j,"reversed" if R<l else "overlap")
        a = min(l for l,r in br)
        b = max(r for l,r in br)
        for name in list(ok):
            g = fs[name]
            assert len(g)==d
            if sign(g,a)!=sg or sign(g,b)!=sg:
                ok.remove(name)
    return horizontal,contrary,ok

Ps = [{(0,0):1}]
saved = {}
history = {}
first_reversal = None
for k in range(1,K+1):
    Ps = [step(P,False) for P in Ps]+[step(Ps[-1],True)]
    if k<4:
        continue
    B = rows(k,Ps)
    if k==4:
        assert B[0]==(21,862,1895) and B[-1]==(3,61,83)
    hor,witness,ok = study(k,B,saved.pop(k-2,None))
    saved[k] = B
    if not hor and first_reversal is None:
        first_reversal = (k,witness)
    for name in ok|({"horizontal"} if hor else set()):
        history.setdefault(name,[]).append(k)
    if k%10==0:
        print("k",k,"horizontal",hor,"common interlacers",sorted(ok),
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
print("exact common-sign certification: every k from 4 through",k)
print("first horizontal exception:",first_reversal)
for name,vals in sorted(history.items()):
    missing = sorted(set(range(6 if name.startswith("k-2") else 4,k+1))-set(vals))
    print(name,"passed",len(vals),"first/last",vals[0],vals[-1],"missing",missing)
```
