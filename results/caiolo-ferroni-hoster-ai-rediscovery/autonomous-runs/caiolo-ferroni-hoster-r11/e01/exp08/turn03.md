```python
from math import comb
from time import monotonic

# Independent computation on the tip-DELETED lattice, using Theorem 4.1.
# L_S is a partial transversal; U_T is the union of all legs in nonempty T.
# For S nonempty in T, |mu(L_S,U_T)| = product(m_i for i in T-S).
# For S empty, |mu(0,U_T)| = product(m_i for i in T)-1.
# The other intervals (L,L and U,U) are Boolean.
#
# P[k,s] is the coefficient of y_1...y_s in H*(U_[k]), with m_i=2+y_i.
# Grouping by penultimate flat gives, with h_l=x+...+x^(l-1),
# P[k,s] = 2^(k-s) B_k - [s=0](1+h_(k+1))
#          + sum_{max(1,s)<=j<k} binom(k-s,j-s) h_(k-j) P[j,s].
# Here B_k=1+sum_j binom(k,j) A_j h_(k-j+1), from the L-terms.
K = 100
C = [[comb(i,j) for j in range(i+1)] for i in range(K+1)]
A = [[1]]
P = [[]]
start = monotonic()

def gamma(p,k):
    p = p[:]
    g = []
    for i in range(k//2+1):
        v = p[i]
        g.append(v)
        for e,w in enumerate(C[k-2*i]):
            p[i+e] -= v*w
    assert not any(p)
    return g

def val(q,num,shift):
    v = q[-1]
    h = shift
    for c in q[-2::-1]:
        v = (c << h)-v*num
        h += shift
    return v

def certify(Q,k):
    d = k//2
    assert all(q[0]>0 and q[-1]>0 for q in Q)
    if d==1:
        return []
    check = [Q[0],Q[-1]]+Q[1:-1]
    for bits in (0,2,4,6):
        cert = []
        want = -1
        for e in range(-k-6,2*k.bit_length()+8):
            for m in range(1<<bits,2<<bits):
                shift = max(0,bits-e)
                num = m << max(0,e-bits)
                z = min(shift,(num & -num).bit_length()-1)
                u,h = num >> z,shift-z
                if all(want*val(q,u,h)>0 for q in check):
                    cert.append((u,h))
                    want *= -1
                    if len(cert)==d-1:
                        return cert
    return None

certified = []
failed = []
for k in range(1,K+1):
    f = A[-1]
    A.append([(i+1)*(f[i] if i<len(f) else 0)
              +(k-i)*(f[i-1] if i else 0) for i in range(k)])
    B = [1]+[0]*k
    for j in range(k):
        for i,v in enumerate(A[j]):
            w = C[k][j]*v
            for h in range(1,k-j+1):
                B[i+h] += w
    row = []
    for s in range(k+1):
        diff = [0]*(k+2)
        for j in range(max(1,s),k-1):
            w = C[k-s][j-s]
            for i,v in enumerate(P[j][s]):
                u = w*v
                diff[i+1] += u
                diff[i+k-j] -= u
        p = []
        total = 0
        for i,v in enumerate(B):
            total += diff[i]
            p.append(total+(v << (k-s))-(s==0))
        row.append(p)
    P.append(row)
    if k==1:
        continue
    Q = [gamma(p,k) for p in row[:k]]
    cert = certify(Q,k)
    if cert is None:
        failed.append(k)
    else:
        certified.append(k)
        if k==8:
            print("k=8: Q0,Q1:", Q[:2])
            print("minimum signed cleared evaluations over s=0,...,7:",
                  [min(q[0] for q in Q)]+
                  [min((-1)**i*val(q,u,h) for q in Q)
                   for i,(u,h) in enumerate(cert,1)]+
                  [min(q[-1] for q in Q)])
            print("k=8: negative separator magnitudes:",
                  [(u,1<<h) for u,h in cert],flush=True)
        if k in (80,90,100):
            print("k",k,"certificate length",len(cert),
                  "first/last (numerator,denominator)",
                  [(u,1<<h) for u,h in (cert[0],cert[-1])],flush=True)
    if monotonic()-start>235:
        break
print("Completed through k =",k,"unresolved:",failed,
      "number of certified positive (a,b) pairs:",sum(k-1 for k in certified))
```
