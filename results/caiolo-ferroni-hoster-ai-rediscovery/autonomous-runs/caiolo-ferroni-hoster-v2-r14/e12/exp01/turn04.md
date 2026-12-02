```python
from math import comb
from time import monotonic

# Keep k=1, allow an arbitrary number m of dimension-one branches, and
# certify whole orthants of branch sizes q_i >= 2, not just field samples.
# Write H = sum_j e_j(q_1-2,...,q_m-2) h[m,j]. For each rank, try
# simultaneous rational separators for all the gamma(h[m,j]) and controls.
M = 64
start = monotonic()

def box_add(out, f, w, length):
    # out += w * f * (x + ... + x^length)
    acc = 0
    for i in range(1, len(f)+length):
        if i <= len(f):
            acc += f[i-1]
        if i > length:
            acc -= f[i-length-1]
        out[i] += w*acc

def gamma(h):
    m = len(h)-1
    assert h == h[::-1]
    g = list(h[:m//2+1])
    for j in range(len(g)):
        for i in range(j+1,len(g)):
            g[i] -= g[j]*comb(m-2*j,i-j)
    return g

def val(g,p,s):
    # Sign at -p/2^s, with positive denominator cleared.
    v = g[-1]
    sh = 0
    for u in reversed(g[:-1]):
        sh += s
        v = (u << sh)-p*v
    return v

def separators(gs,m,steps=8):
    d = m//2
    assert all(len(g)==d+1 and min(g)>0 for g in gs)
    want = 1
    seps = []
    if d <= 1:
        return seps
    for e in range(-2*m-8,m+5):
        for j in range(steps):
            p,s = steps+j,steps.bit_length()-1-e
            if s<0:
                p <<= -s
                s = 0
            while s and p%2==0:
                p //= 2
                s -= 1
            if all((-1)**want*val(g,p,s)>0 for g in gs):
                seps.append((p,s))
                want += 1
                if want == d:
                    return seps
    return seps

# Split Theorem 4.1 at its penultimate flat. For a nonempty chosen
# subset J of branches not spanning the core, the lower interval is
# Boolean, the multiplicity is prod_{i in J} q_i, and the upper absolute
# Mobius number is prod_{i outside J} q_i. For a flat spanning the core,
# the upper interval is Boolean. Bottom absolute mu is prod_i q_i in
# the control and prod_i q_i - 1 after deleting the shared point.
A = [[1]]
hc = [[ [1] ]]
hd = [None]
passed, misses = [], []
examples = {}
for m in range(1,M+1):
    prev = A[-1]
    A.append([(i+1)*(prev[i] if i<len(prev) else 0)
              +(m-i)*(prev[i-1] if i else 0) for i in range(m)])
    common = [1]*(m+1)
    for b in range(1,m):
        box_add(common,A[b],comb(m,b),m-b)
    cvec,dvec = [],[]
    for j in range(m+1):
        f = [v << (m-j) for v in common]
        for b in range(j,m-1):
            box_add(f,hc[b][j],comb(m-j,b-j),m-b-1)
        if j==0:
            h = [v-1 for v in common]
            # Constant after substitution is q_i=2, not q_i=1.
            h = [(v << m)-1 for v in common]
            for b in range(1,m-1):
                box_add(h,hd[b][0],comb(m,b),m-b-1)
        else:
            h = f
        cvec.append(f)
        dvec.append(h)
    hc.append(cvec)
    hd.append(dvec)
    if m==2:
        assert dvec[0] == [3,11,3]
        assert cvec[0] == [4,13,4]
    # The j>0 polynomials are identical for deletion and control.
    gs = [gamma(dvec[0]),gamma(cvec[0]),gamma(cvec[-1])]
    gs.extend(gamma(f) for f in cvec[1:-1])
    ss = separators(gs,m)
    if len(ss) != max(0,m//2-1):
        ss = separators(gs,m,32)
    if len(ss) == max(0,m//2-1):
        passed.append(m)
        if m in (4,8,16,32,64):
            examples[m] = ss
    else:
        misses.append((m,len(ss),m//2-1))
    if m==4:
        print("rank 5 ascending gamma coefficient vectors (deleted constant, "
              "control constant, then j=1..4):",
              [gamma(dvec[0]),gamma(cvec[0])]+[gamma(f) for f in cvec[1:]],flush=True)
    if m%8==0:
        print("branches through",m,"passed",len(passed),"misses",misses[-4:],
              "elapsed",round(monotonic()-start,1),flush=True)

print("whole orthants certified (branch counts)",passed)
print("grid misses (not root deficits)",misses)
print("certifying t=p/2^s at z=-t, in increasing order", examples)
```
