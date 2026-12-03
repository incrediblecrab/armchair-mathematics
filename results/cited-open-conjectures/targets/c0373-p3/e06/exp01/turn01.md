```python
from pathlib import Path
import tempfile, sys, importlib.util
root = Path(tempfile.mkdtemp(prefix="lis_tw_"))
print("workspace", root, "flint", bool(importlib.util.find_spec("flint")),
      "gmpy2", bool(importlib.util.find_spec("gmpy2")), flush=True)

(root / "seed.py").write_text(r'''
from math import isqrt
from mpmath import iv

B = 1856
S = 1 << B
def up(a,b):
    return -((-a)//b)

def seed64():
    # The positive-axis Airy asymptotics have error bounded by the first
    # omitted term. Evaluate both expansions at zeta=1024/3.
    iv.prec = B+64
    I = iv.mpf
    zeta = I(1024)/3
    term = I(1)
    a = I(1)
    v = I(1)
    for j in range(1,681):
        term = -term*((6*j-5)*(6*j-1))/(72*j*zeta)
        dt = -term*(6*j+1)/(6*j-1)
        if j < 680:
            a += term
            v += dt
        else:
            pm = I([-1,1])
            a += pm*abs(term)
            v += pm*abs(dt)
    c = iv.exp(-zeta)/(2*iv.sqrt(iv.pi))
    x14 = iv.sqrt(iv.sqrt(I(64)))
    ai = c*a/x14
    nai1 = c*v*x14
    eps = 2*ai**2/64
    q = ai*(1+I([0,1])*eps)
    qp = -nai1*(1+I([0,3])*eps)  # supplied Lemma 3.13
    def grid(y):
        ans = []
        for j,(sign,man,exp,bc) in enumerate(y._mpi_):
            num = -int(man) if sign else int(man)
            exp += B
            ans.append(num<<exp if exp >= 0 else
                       (num//(1<<-exp) if j==0 else up(num,1<<-exp)))
        return ans
    l,u = grid(q)
    v,w = grid(qp)
    return (l+u)//2,(v+w)//2,up(u-l,2),up(w-v,2)

def step(A,D,N,state):
    # s=(A-t)/D, 0<=t<=1. Integer coefficients represent P(t)*S.
    q,p,eq,ep = state
    co = [q,(-p)//D]
    sq = []
    for i in range(N-1):
        sq.append(sum(co[j]*co[i-j] for j in range(i+1))//S)
        cube = sum(sq[j]*co[i-j] for j in range(i+1))//S
        co.append((A*co[i]-(co[i-1] if i else 0)+2*D*cube)//
                  (D**3*(i+1)*(i+2)))
    c1 = sum(map(abs,co))
    # Bound S * sup |P_ss-sP-2P^3|. Floor errors cover all low
    # coefficients; weighted l1 norms cover every remaining coefficient.
    low = D*D*(N+1)**3 + 2*(N+1)*(1+up(c1,S))
    high = []
    for b in (1,2,3,4,5):
        c = sum(abs(v)<<(b*j) for j,v in enumerate(co))
        high.append(up(up((abs(A)+(1<<b))*c,D)+up(2*c**3,S*S),
                       1<<(b*(N-1))))
    res = low+min(high)
    K = 1+isqrt(up(abs(A)+1,D) + up(6*(c1+S)**2,S*S))
    e0 = max(eq,up(ep+D,K))  # includes the floor in co[1]
    # Bootstrap |q-P|<=1. For the norm max(|error|,|error'|/K)
    # the growth factor is exp(K/D) <= (1-K/(64D))^-64.
    assert K < 64*D
    err = up((e0+up(res,D*K))*(64*D)**64,(64*D-K)**64)
    assert err < S
    return sum(co), -D*sum(i*v for i,v in enumerate(co)), err, K*err
''')
sys.path.insert(0,str(root))
from seed import seed64, step, B, S
import pickle
state = seed64()
print("64: q, initial absolute error (upper powers of 2)",
      state[0].bit_length()-B, state[2].bit_length()-B, flush=True)
data = {}
for D, start, stop, N in [(2,64,8,176),(8,8,-8,176)]:
    for A in range(start*D,stop*D,-1):
        state = step(A,D,N,state)
        if D == 8 or A-1 == 8*D:
            data[8*(A-1)//D] = state
        if (A-1) % (8*D) == 0:
            print("s", (A-1)//D, "q in millionths",
                  ((state[0]-state[2])*10**6//S,
                   -(-((state[0]+state[2])*10**6)//S)),
                  "absolute error < 2^", state[2].bit_length()-B, flush=True)
with (root/"centers.pkl").open("xb") as f:
    pickle.dump(data,f)
print("validated centers",len(data),"worst q or q' error < 2^",
      max(max(v[2:]).bit_length() for v in data.values())-B)
```
