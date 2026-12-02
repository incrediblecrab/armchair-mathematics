```python
import tempfile
from pathlib import Path
from collections import Counter
from fractions import Fraction
import numpy as np

work = Path(tempfile.mkdtemp(prefix="tits_marks_", dir="."))
print("Artifact directory:", work, flush=True)
cols = [
(3,2,4,40,1616,32,1088,2176,33587456,1536,1024,2048,69632,679936,540672,32768,65536,655360,1310720,524288,1048576,2097152,12582912,8388608,16809984,33554432),
(1,3,4,8,16,40,80,128,256,528,1616,2176,4096,8192,24576,33587456,69632,139264,262144,679936,1310720,2097152,4194304,12582912,16777472,33554432),
(1,26,20,8,16,416,320,128,256,512,16790528,10240,4096,8192,16384,425984,327680,131072,262144,6815744,5242880,2097152,4194304,8388608,16777216,33562624),
(1,2,4,10,22,32,64,160,352,512,1024,2048,5120,16788480,16384,32768,65536,163840,360448,524288,1048576,2621440,5767168,8388608,16777216,33555456),
(1,22,28,24,16,352,448,384,256,512,16788480,16791552,12288,8192,16384,360448,458752,393216,262144,5767168,7340032,6291456,4194304,8388608,16777216,33558528)]
def apply(a,x):
    y = 0
    while x:
        b = x & -x
        y ^= a[b.bit_length()-1]
        x ^= b
    return y
def orbit(x,gens,act):
    q = [x]; ix = {x:0}
    for v in q:
        for a in gens:
            y = act(a,v)
            if y not in ix:
                ix[y] = len(q); q.append(y)
    return q,ix
pts,ix = orbit(1<<23,cols,apply)
assert len(pts)==1755
R = np.array([[ix[apply(a,x)] for x in pts] for a in cols], dtype=np.uint16)
triple,_ = orbit(0,R[:2],lambda a,x:int(a[x]))
assert len(triple)==3
def on_line(a,t):
    return tuple(sorted(int(a[x]) for x in t))
lines,li = orbit(tuple(sorted(triple)),R,on_line)
assert len(lines)==2925 and set(Counter(x for L in lines for x in L).values())=={5}
S = np.array([[li[on_line(a,t)] for t in lines] for a in R], dtype=np.uint16)

rng = np.random.default_rng(224)
def inverse(a):
    b = np.empty_like(a)
    b[a] = np.arange(len(a),dtype=a.dtype)
    return b
both = np.concatenate((R,S+1755),axis=1)
eye = np.arange(both.shape[1],dtype=np.uint16)
def word():
    a = eye
    for j in rng.integers(0,5,size=22):
        a = both[j][a]
    return a
derived = []
for _ in range(8):
    a,b = word(),word()
    derived.append(inverse(a)[inverse(b)[a[b]]])
G = np.array(derived)
P,L = G[:,:1755].copy(),(G[:,1755:]-1755).copy()
np.savez(work/"gens.npz", R=R,S=S,P=P,L=L,lines=np.array(lines,dtype=np.uint16))

def transversal(gens):
    n = gens.shape[1]
    T = np.empty((n,n),dtype=np.uint16)
    T[0] = np.arange(n,dtype=np.uint16)
    q = [0]; seen = {0}
    for x in q:
        for a in gens:
            y = int(a[x])
            if y not in seen:
                T[y] = a[T[x]]
                q.append(y); seen.add(y)
    assert len(q)==n
    return T
def closure(gens,ident,limit):
    el = [ident]; seen = {ident.tobytes()}
    for h in el:
        for a in gens:
            b = a[h]; k = b.tobytes()
            if k not in seen:
                seen.add(k); el.append(b)
        assert len(el)<=limit
    return el,seen

size = 17971200
for label,gens in [("points",P),("lines",L)]:
    n = gens.shape[1]; hsize = size//n
    T = transversal(gens)
    ident = T[0]
    hs = []; el = [ident]; seen = {ident.tobytes()}
    for _ in range(400):
        x = int(rng.integers(n)); a = gens[int(rng.integers(len(gens)))]
        h = inverse(T[a[x]])[a[T[x]]]
        assert h[0]==0
        if h.tobytes() not in seen:
            hs.append(h)
            el,seen = closure(hs,ident,hsize)
            if len(el)==hsize:
                break
    assert len(el)==hsize
    F = Counter(int(np.count_nonzero(h==ident)) for h in el)
    delta = 1-sum(Fraction(v,hsize*f) for f,v in F.items())
    D = delta*size
    assert D.denominator==1
    print(label, "degree",n,"stabilizer",hsize,"F:count",dict(sorted(F.items())),
          "D",D,"delta",delta,"325D-89|G|",325*D-89*size,flush=True)
    if n==2925:
        assert delta==Fraction(89,325)
    np.save(work/(label+"_stabgens.npy"),np.array(hs))
    if n==1755:
        np.save(work/"point_transversal.npy",T)
        np.save(work/"point_stabilizer.npy",np.array(el))
    del el,seen,T
```
