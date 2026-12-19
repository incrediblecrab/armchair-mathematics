```python
import itertools
from fractions import Fraction as F
import numpy as np

# H acts on columns. A(r)/38 is the horizontal dual norm.
R = [(a, b, abs(5*a+b) + abs(7*b-3*a))
     for a in range(15) for b in range(-10, 11)
     if (a > 0 or b > 0) and abs(5*a+b) + abs(7*b-3*a) <= 76]
E = list(itertools.product((-1, 0, 1), repeat=2))

def point(x, y, z, D):
    # w=(x,y)/D, h=z/D. Return minima and all witnesses up to sign.
    pp = []
    for k in range(17):
        i, j = (2*k*x+D)//(2*D), (2*k*y+D)//(2*D)
        for e, f in E:
            c, d = e-i, f-j
            if (k,c,d) == (0,0,0):
                continue
            u, v = k*x+c*D, k*y+d*D
            pp.append((abs(7*u+3*v)+abs(-u+5*v)+k*z, (c,d,k)))
    qq = [(38*D, (0,0,1))]
    for a,b,A in R:
        s = a*x+b*y
        m = (2*s+D)//(2*D)
        qq.append((A*z+38*abs(s-m*D), (a,b,m)))
    p, q = min(pp)[0], min(qq)[0]
    return (F(p,D), F(q,38*z), F(p*q,38*D*z),
            [t for v,t in pp if v == p], [t for v,t in qq if v == q])

print("Equality control (primal, dual, product, indices):", point(21,27,38,38), flush=True)
assert point(21,27,38,38)[:3] == (6,F(1,2),3)

# By negating w it suffices to cover 0 <= w1 <= 1/2.
# Each box is [i,i+1]/(38N) x [j,j+1]/(38N) x [l,l+1]/(6N).
# At its center the common denominator is D=228N; the three half-width
# numerators are 3, 3, 19. All pruning and witness tests use integers.
def batch(boxes, N):
    D = 228*N
    i,j,l = boxes.T
    x,y,z = 3*(2*i+1), 3*(2*j+1), 19*(2*l+1)
    lo,hi = z-19,z+19
    pc = np.full(len(i), 8*D, dtype=np.int64)
    pu = pc.copy()
    for k in range(1,17):
        u = (k*x+D//2)%D-D//2
        v = (k*y+D//2)%D-D//2
        best = np.full(len(i), 100*D, dtype=np.int64)
        for e,f in E:
            s,t = u+e*D,v+f*D
            best = np.minimum(best, abs(7*s+3*t)+abs(5*t-s))
        pc = np.minimum(pc,best+k*z)
        # 42 = max ||H(delta_x,delta_y)||_1 for |delta_x|,|delta_y| <= 3.
        pu = np.minimum(pu,best+k*(hi+42))
    qc = np.full(len(i), 38*D, dtype=np.int64)
    qu = qc.copy()
    for a,b,A in R:
        dist = abs((a*x+b*y+D//2)%D-D//2)
        qc = np.minimum(qc,A*z+38*dist)
        far = np.minimum(D//2, dist+3*(abs(a)+abs(b)))
        qu = np.minimum(qu,A*lo+38*far)
    # pu/D bounds the primal above. qu/(38*lo) bounds the UNscaled
    # dual above since each vertical contribution decreases with h.
    hit = np.flatnonzero(pc*qc > 114*D*z)
    if len(hit):
        t = hit[0]
        X,Y,Z = map(int,(x[t],y[t],z[t]))
        print("COUNTEREXAMPLE w,h:", F(X,D), F(Y,D), F(Z,D),
              "exact certificate:", point(X,Y,Z,D), flush=True)
        raise SystemExit
    keep = pu*qu > 114*D*lo
    # Float ordering is only for picking a diagnostic point, never for pruning.
    t = np.argmax((pc*qc)/z)
    return boxes[keep], (F(int(pc[t]*qc[t]),int(38*D*z[t])),
                         tuple(F(int(v),D) for v in (x[t],y[t],z[t])))

boxes = np.array(list(itertools.product(range(19),range(38),range(3,16))),dtype=np.int64)
children = np.array(list(itertools.product(range(2),repeat=3)),dtype=np.int64)
for depth in range(9):
    N = 2**depth
    parts, top = [], (F(0),())
    for start in range(0,len(boxes),2048):
        active, peak = batch(boxes[start:start+2048],N)
        parts.append(active)
        top = max(top,peak)
    active = np.concatenate(parts)
    print("depth",depth,"tested",len(boxes),"unresolved",len(active),
          "best center",str(top[0]),tuple(map(str,top[1])),flush=True)
    if len(active)==0:
        print("Entire family excluded.")
        break
    if depth in (4,8):
        parent, counts = np.unique(active//N,axis=0,return_counts=True)
        print("unresolved base cells (i,j,l; counts), first 60 of",len(parent),":",
              [(a.tolist(),int(c)) for a,c in zip(parent[:60],counts[:60])],flush=True)
        print("sample unresolved indices:",active[::max(1,len(active)//12)][:12].tolist(),flush=True)
    if len(active)>60000 or depth==8:
        break
    boxes = (2*active[:,None,:]+children).reshape(-1,3)
```
