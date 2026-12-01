```python
from math import comb
from time import monotonic

# Does A_k itself separate the zeros? It is the polynomial in the
# tip-deletion correction, so its zeros are unchanged as sign-test points
# when the tip is deleted. Work in gamma coordinates throughout.
K = 100
C = [[comb(i,j) for j in range(i+1)] for i in range(K+1)]

def gamma(p,k):
    p = p[:] + [0]*(k+1-len(p))
    q = []
    for i in range(k//2+1):
        q.append(p[i])
        for h,w in enumerate(C[k-2*i]):
            p[i+h] -= w*q[-1]
    assert not any(p)
    return q

A = [[1]]
B,D = [],[]
for j in range(K+1):
    if j:
        f = A[-1]
        A.append([(h+1)*(f[h] if h<len(f) else 0)
                  +(j-h)*(f[h-1] if h else 0) for h in range(j)])
    b,d = [0]*(j+1),[0]*(j+1)
    for i in range(j+1):
        w = C[j][i]
        for h,v in enumerate(A[i]):
            b[j-i+h] += w*v
            d[h] += (-1)**(j-i)*w*v
    B.append(gamma(b,j))
    D.append(gamma(d,j))

def components(k):
    basis = []
    for j in range(k+1):
        u = [0]*(1+k//2)
        for i,v in enumerate(B[j]):
            for h,w in enumerate(D[k-j]):
                u[i+h] += v*w
        basis.append(u)
    correction = gamma([a+b for a,b in zip(A[k]+[0],[0]+A[k])],k)
    out = []
    for s in range(k):
        q = [-v for v in correction] if not s else [0]*len(correction)
        for j in range(s,k+1):
            w = C[k-s][j-s] << (j-s)
            for i,v in enumerate(basis[j]):
                q[i] += w*v
        out.append(q)
    return out

def sign(q,u,h):
    if u==0:
        return (q[0]>0)-(q[0]<0)
    z = min(h,(u & -u).bit_length()-1)
    u,h = u>>z,h-z
    v = q[-1]
    for i,c in enumerate(reversed(q[:-1]),1):
        v = (c << (i*h))-u*v
    return (v>0)-(v<0)

def brackets(R,k):
    if len(R)==1:
        return []
    for bits in (0,2,4,6,8):
        result = []
        prev,ph,last = 0,0,1
        for e in range(-k-5,2*k.bit_length()+8):
            for m in range(1<<bits,2<<bits):
                u,h = m << max(0,e-bits),max(0,bits-e)
                sg = sign(R,u,h)
                if not sg:
                    continue
                if sg != last:
                    t = max(h,ph)
                    result.append((prev << (t-ph),u << (t-h),t))
                    if len(result)==len(R)-1:
                        return result
                prev,ph,last = u,h,sg
    raise ArithmeticError(("could not bracket Eulerian gamma roots",k))

def certify(k):
    R = gamma(A[k],k-1)
    Q = components(k)
    Q = [Q[-1],Q[0]] + Q[1:-1]
    assert all(q[0]>0 and q[-1]>0 for q in Q)
    boxes = []
    for i,(l,r,h) in enumerate(brackets(R,k),1):
        want = (-1)**i
        for iteration in range(3*k+60):
            if all(sign(q,l,h)==want and sign(q,r,h)==want for q in Q):
                boxes.append((l,r,h))
                break
            mid = l+r
            l,r,h = 2*l,2*r,h+1
            sm = sign(R,mid,h)
            if sm==0:
                if any(sign(q,mid,h)!=want for q in Q):
                    return None,(i,"wrong sign at exact Eulerian zero")
                boxes.append((mid,mid,h))
                break
            if sm==want:
                r = mid
            else:
                l = mid
        else:
            return None,(i,"did not certify after refinement")
    return boxes,None

start = monotonic()
done = []
for k in range(2,K+1):
    boxes,problem = certify(k)
    if problem:
        print("Natural interlacer unresolved:",k,problem,flush=True)
        break
    done.append(k)
    if k==8:
        print("k=8: gamma(A_8) ascending:",gamma(A[k],k-1))
        print("k=8: certified boxes for positive magnitudes (l,r,denom):",
              [(l,r,1<<h) for l,r,h in boxes],flush=True)
    if k%20==0:
        print("k =",k,"all components strictly alternate at every Eulerian gamma root",
              flush=True)
    if monotonic()-start>225:
        break
print("Canonical A_k interlacer certified for k=2 through",done[-1] if done else None,
      "; splits covered:",sum(k-1 for k in done))
```
