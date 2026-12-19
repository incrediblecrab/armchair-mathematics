```python
from pathlib import Path
from tempfile import mkdtemp

out = Path(mkdtemp(prefix="randic-cert-", dir=".")).resolve()
source = r'''
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import numpy as np

OUT = Path(__file__).resolve().parent
S, UNIT, HINF, WINF = 1000, 6000, 3073, 10000
Z, R = ("Z", 0, 0), ("R", 1, 1)
INTERIOR = {"F", "M", "P", "FP"}
BANDS = [(i,i) for i in range(2,11)] + [
    (11,16),(17,32),(33,64),(65,128),(129,256),(257,512),
    (513,1024),(1025,WINF)]
assert len(BANDS) == 17

# For B nonempty, 25*t^2-512*(5*t-128)=(5*t-256)^2.
# A maximizing neighbor of i in B belongs to B, and is used at most
# five times. Thus sum(y-32)<=5*sum(x-32) on B. Cauchy gives
# sum(x^2/y)>=|B|*512/25. The following rational comparison proves
# (2/sqrt(3)-1/96)*512/25 > 23, without a per-layer assumption.
assert 3*15**2 < 4*13**2
assert (15*96-13)*512 > 23*13*96*25

@lru_cache(None)
def lut(d):
    row = np.zeros(HINF+1, dtype=np.int64)
    for h in range(d+1,HINF):
        v = S - ((isqrt(4*S*S*d*h)-S*d)//h)
        lhs = S*(h+d)-v*h
        assert lhs <= 0 or lhs*lhs <= 4*S*S*d*h
        assert (lhs+h) > 0 and (lhs+h)**2 > 4*S*S*d*h
        row[h] = v
    row[HINF] = S
    return row

def g(d,h):
    return lut(d)[h]

def root_g(d,h):
    d,h = np.broadcast_arrays(d,h)
    ans = np.zeros(d.shape, dtype=np.int64)
    for a in np.unique(d):
        np.copyto(ans,g(int(a),h),where=(d==a))
    return ans

def axes(tags, alphabets):
    m = len(tags)
    layers = []
    for i,(tag,alphabet) in enumerate(zip(tags,alphabets)):
        shape = [1]*m
        shape[i] = -1
        lo,hi = np.array(alphabet,dtype=np.int64).T
        layers.append((tag,lo.reshape(shape),hi.reshape(shape)))
    return layers

def caps(a,b,c):
    if b[0]=="Z":
        return (0,0,0)
    if b[0]=="R":
        return (0,0,c[2])
    p = a[2]
    if b[0] in INTERIOR and a[0]!="R":
        # At width two the two vertices need disjoint, nonempty parent sets.
        p = p - (b[2]==2)
    same = b[2]-1
    if b[0]=="M":
        same = np.where(b[2]==2,0,same)
    child = c[2] - int(c[0] in INTERIOR)
    return (p,same,child)

def degree(triple,delta):
    return np.minimum(delta,sum(caps(*triple)))

def mx(a,b,c):
    return np.maximum(a,np.maximum(b,c))

def score(window,delta):
    a,b,c,d,e = window
    hd = degree((c,d,e),delta)
    if c[0]=="R":
        return 6*root_g(d[1],hd)
    hb = degree((a,b,c),delta)
    hc = degree((b,c,d),delta)
    p,m,n = caps(b,c,d)
    assert np.all(p>=1) and np.all(m>=0) and np.all(n>=0)
    H = mx(np.where(p>0,hb,0),np.where(m>0,hc,0),np.where(n>0,hd,0))

    def vertex(sender):
        # One parent is compulsory even for an ordinary leaf; a designated
        # sender also reserves one child. Fill the other slots by descending
        # neighbor-degree cap, respecting the three category capacities.
        cp,cm,cn = p-1,m,n-sender
        v1 = np.where(cp>=1,hb,0)
        v2 = np.where(cm>=1,hc,0)
        v3 = np.where(cn>=1,hd,0)
        first = mx(v1,v2,v3)
        second = np.maximum(
            mx(np.where(cp>=2,hb,0),np.where(cm>=2,hc,0),np.where(cn>=2,hd,0)),
            mx(np.minimum(v1,v2),np.minimum(v1,v3),np.minimum(v2,v3)))
        # Every degree >=4 has total charge <= G(4,H) thousandths.
        best = np.where(hc>=4,6*g(4,H),0)
        for q in range(1+sender,4):
            total = g(q,hb) + (g(q,hd) if sender else 0)
            if q>=2+sender:
                total = total + g(q,first)
            if q>=3+sender:
                total = total + g(q,second)
            best = np.maximum(best,np.where(hc>=q,(6//q)*total,0))
        return best

    ordinary = vertex(0)
    senders = 2 if d[0] in INTERIOR else int(d[0]=="T")
    base = 1 if c[0]=="T" else 2
    ans = base*UNIT+(c[1]-senders)*(ordinary-UNIT)
    if senders:
        designated = vertex(1)
        assert np.all(designated<=ordinary)
        ans = ans+senders*(designated-UNIT)
    # This substitution is valid only after summing the whole sequence.
    return np.where(c[1]==1025,(base-23)*UNIT,ans)

def partial(layers, positions, delta):
    padded = [Z,Z]+layers+[Z,Z]
    return sum(score(padded[i:i+5],delta) for i in positions)

def materialize(x,shape):
    x = np.broadcast_to(x,shape)
    assert x.min()>=-2**30 and x.max()<=2**30
    return x.astype(np.int32)

def run(K):
    opened = K==3
    I = BANDS if opened else [(i,i) for i in range(2,K+3)]
    T = [(1,1)]+(I if opened else [(i,i) for i in range(2,K+2)])
    delta = HINF if opened else K+2
    N = len(I)
    shape = (N,)*4
    W = np.empty(shape+(N,),dtype=np.int32)
    E = np.empty(shape+(len(T),),dtype=np.int32)
    hist = axes("MMMM",[I]*4)
    for j,(lo,hi) in enumerate(I):
        W[...,j] = materialize(score(hist+[("M",lo,hi)],delta),shape)
    ehist = axes("MMMP",[I]*4)
    for j,(lo,hi) in enumerate(T):
        E[...,j] = materialize(partial(ehist+[("T",lo,hi)],range(2,5),delta),shape)

    prefix = materialize(partial([R]+axes("FMMM",[I]*4),range(3),delta),shape)
    tables = dict(interior=np.array(I),terminal=np.array(T),transition=W,
                  ending=E,prefix=prefix,unit=UNIT)
    roots = []
    def record(label,arr,alphabet_seq):
        ix = np.unravel_index(int(arr.argmax()),arr.shape)
        roots.append((int(arr[ix]),label,tuple(alphabet_seq[i][v][0] for i,v in enumerate(ix))))

    neg = -10**14
    for r in range(1,5):
        tags = [("FP" if i==1==r-1 else "F" if i==1 else
                 "P" if i==r-1 else "M") for i in range(1,r)] + ["T"]
        alph = [I]*(r-1)+[T]
        layers = axes(tags,alph)
        A = materialize(partial([R]+layers,range(r+1),delta),tuple(map(len,alph)))
        tables["short"+str(r)] = A
        cost = sum(x[1]-2 for x in layers[:-1])+layers[-1][1]-1
        record("r="+str(r),np.where(cost>=K if opened else cost==K,A,neg),alph)

    # All four widths of a history have already been debited. b is excess
    # still required, exact for K=1,2 and a lower bound for K=3.
    tc = np.array([a-1 for a,_ in T])
    ic = [a-2 for a,_ in I]
    end = np.stack([E[...,tc>=b if opened else tc==b].max(axis=-1)
                    for b in range(K+1)]).astype(np.int64)
    U = end.copy()
    for iteration in range(1,65):
        V = end.copy()
        for b in range(K+1):
            for j,cost in enumerate(ic):
                if not opened and cost>b:
                    continue
                q = max(b-cost,0)
                V[b] = np.maximum(V[b],W[...,j]+U[q,...,j])
        if np.array_equal(U,V):
            break
        U = V
    tables["potential"] = U
    used = sum(x[1]-2 for x in hist)
    need = np.clip(K-used,0,K)
    continuation = np.take_along_axis(U,need[None,...],axis=0)[0]
    longroot = prefix+continuation
    record("r>=5",longroot if opened else np.where(used<=K,longroot,neg),[I]*4)
    target = {1:-174,2:-269,3:-89}[K]*6
    file = OUT/("k%d.npz"%K)
    np.savez_compressed(file,**tables)
    print("K",K,"fixed",np.array_equal(U,V) if iteration<64 else "needs independent check",
          "iteration",iteration,"root maxima (units 1/6000; widths are band lows)",roots,
          "target",target,"worst",max(roots),"sha256",sha256(file.read_bytes()).hexdigest(),
          flush=True)

if __name__=="__main__":
    for K in (1,2,3):
        run(K)
'''
script = out / "generate.py"
script.write_text(source)
print("Certificate directory:", out, flush=True)
exec(compile(source, str(script), "exec"), {"__name__": "__main__", "__file__": str(script)})
```
