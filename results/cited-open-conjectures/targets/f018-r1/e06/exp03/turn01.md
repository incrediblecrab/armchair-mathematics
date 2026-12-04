```python
from math import comb, gcd
from functools import reduce

# Turns 0,1,2: (15^A,24^B,25^C), (57^D), (17^E,18^F).
# The seed order is (03,36,06,02,35,68).
def row(N):
    A, B, C = N, N*N, N*N
    D, E, F = N**3, N**3, N*N
    H, delta, k1 = N, N*N, N*N//2
    P, W, K = A+B+C-k1, E+F, D+E
    k2 = K-delta
    h0, h1, h2 = P+W-H, P, delta
    center0 = (h2-h1-W, k1+h0-h2-(A+B+C), k2+h1-h0-D,
               h0-A-W, h1-B, h2-D-E)

    # v = turn-2 twos, g = delta-v = turn-1 nonzeros.
    # Of those v twos, i are 18's, leaving k2+i opportunities for k2 marks.
    # b_v = sum_i C(F,i) C(E,v-i) C(k2+i,i).
    # Its generating function is (1+z)^E * 2F1(-F,k2+1;1;-z).
    bm, b = 0, 1
    dchoose = comb(D, delta)
    ws = [0]*(H+1)
    for v in range(delta+1):
        g = delta-v
        if N <= 6:
            assert b == sum(comb(F,i)*comb(E,v-i)*comb(k2+i,i)
                            for i in range(v+1))
        w = b*dchoose
        # s = turn-2 zeros; m = H-s residual turn-0 nontwos.
        # Choosing which u of the m are zeros and which u of the g are
        # turn-1 twos gives sum_u C(m,u)C(g,u) = C(m+g,m).
        for s in range(H+1):
            m = H-s
            ws[s] += w * (comb(W-v,s)*comb(m+g,m))
        if g:
            dchoose = dchoose*g//(D-g+1)
            num = ((E+F*(k2+1)-v*(2*v+k2+1-F-2*E))*b
                   + (E+F-v+1)*(k2+v-E)*bm)
            bn, rem = divmod(num, (v+1)**2)
            assert rem == 0
            bm, b = b, bn

    # Among the m residual turn-0 nontwos only the 15's are eligible.
    # Every turn-2 zero is eligible. hist[U] is the untilted multiplicity.
    hist = [0]*(H+1)
    for s,w in enumerate(ws):
        m = H-s
        for t in range(m+1):
            hist[s+t] += w*comb(A,t)*comb(P-A,m-t)
    c = [comb(B,k1)*sum(hist[U]*comb(U,q) for U in range(q,H+1))
         for q in range(H+1)]
    return center0, c, hist

def run(N):
    center, a, hist = row(N)
    common = reduce(gcd,a)
    c = [x//common for x in a]
    worst_curv = worst_var = None
    samples = {}
    negative = []
    for q in range(1,N):
        L,M,R = c[q-1:q+2]
        det = M*M-L*R
        if det < 0:
            negative.append(q)
            print("COUNTEREXAMPLE", N, q, (center[0]+q,)+center[1:],
                  "exact L,M,R", a[q-1:q+2], flush=True)
        curv = (det,L*R)
        # Exact V/(mu+mu^2/q) under the binom(U,q-1) tilt.
        var = ((q+1)*R*L+M*L-q*M*M, M*L+M*M)
        assert var[0] >= 0 and var[1]-var[0] == (q+1)*det
        if worst_curv is None or curv[0]*worst_curv[1] < worst_curv[0]*curv[1]:
            worst_curv = (*curv,q)
        if worst_var is None or var[0]*worst_var[1] > worst_var[0]*var[1]:
            worst_var = (*var,q)
        if q in (1,N//2,N-1):
            samples[q] = 10**6*var[0]//var[1]
    if N == 2:
        print("N=2: Laurent center", (center[0]+1,)+center[1:],
              "exact row", a, "det", a[1]**2-a[0]*a[2])
    d,e,qc = worst_curv
    v,t,qv = worst_var
    print("N",N,"tested",N-1,"negative",len(negative),
          "min floor(1e6*(M^2/LR-1)),q",10**6*d//e,qc,
          "max floor(1e6*V/threshold),q",10**6*v//t,qv,
          "V/threshold floors at endpoints and middle",samples,flush=True)

for N in (*range(2,34,2),40,48):
    run(N)
```
