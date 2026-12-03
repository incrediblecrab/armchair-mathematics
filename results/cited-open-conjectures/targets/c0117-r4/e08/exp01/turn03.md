```python
from math import comb
from time import monotonic
import pickle

path = "/tmp/lis-adjacent-bwgiet5i/rows.pickle"
with open(path, "rb") as f:
    cols, _, _, _ = pickle.load(f)

# H_r(w)=h_w(w+r). The hook formula gives a polynomial of degree <=2r:
# H_r(w)=sum_mu (f^mu/r!)^2 prod_{i=1}^r (w+i-mu_i)^2.
# It is valid at w=r-1 too: the sole invalid shape, mu=(r), contributes zero.
def certify(cols, D):
    W = 5*D + 8
    H = []
    for r in range(D+3):
        a = max(1, r-1)
        vals = [cols[w][w+r] for w in range(a, a+2*r+1)]
        line = vals
        right = []
        while line:
            right.append(line[-1])
            line = [y-x for x,y in zip(line,line[1:])]
        # Check the leading coefficient independently: it is 1/r!.
        from math import factorial
        assert right[-1] == factorial(2*r)//factorial(r)
        while a+len(vals) <= W:
            for k in range(2*r-1, -1, -1):
                right[k] += right[k+1]
            vals.append(right[0])
        H.append([None]*a + vals)
        for w in range(a,min(W,len(cols)-1)+1):
            if w+r < len(cols[w]):
                assert H[r][w] == cols[w][w+r]

    def U(d,w):
        return H[d+1][w]-H[d+1][w-1]
    def margin(kind,d,w):
        if kind == "size":
            return U(d+1,w)*H[d][w] - U(d,w)*H[d+1][w]
        if kind == "width":
            return U(d-1,w+1)*H[d][w] - U(d,w)*H[d-1][w+1]
        return H[d][w]*H[d][w+1] - H[d-1][w+1]*H[d+1][w]
    def q(s,j):
        return cols[j][s+1]-cols[j-1][s]
    def direct(kind,d,w):
        s = w+d
        if kind == "size":
            return q(s+1,w)*cols[w][s] - q(s,w)*cols[w][s+1]
        if kind == "width":
            return q(s,w+1)*cols[w][s] - q(s,w)*cols[w+1][s]
        return cols[w][s]*cols[w+1][s+1] - cols[w+1][s]*cols[w][s+1]

    for kind in ("size","width","TP2"):
        coeff_counts = [0,0,0]
        small_counts = [0,0,0]
        bad = []
        zero_values = []
        degrees = []
        for d in range(0 if kind == "size" else 1,D+1):
            a,deg = {"size":(d+2,4*d+3),"width":(d+1,4*d-1),
                     "TP2":(d,4*d)}[kind]
            line = [margin(kind,d,a+i) for i in range(deg+2)]
            newton = []
            while line:
                newton.append(line[0])
                line = [y-x for x,y in zip(line,line[1:])]
            assert newton.pop() == 0
            assert newton[0] == direct(kind,d,a)
            if newton[0] == 0:
                zero_values.append((d,a))
            while newton and newton[-1] == 0:
                newton.pop()
            degrees.append((d,len(newton)-1))
            for k,v in enumerate(newton):
                coeff_counts[1+(v>0)-(v<0)] += 1
                if v<0:
                    bad.append((d,a,k,v))
            for w in range(1,a):
                v = direct(kind,d,w)
                small_counts[1+(v>0)-(v<0)] += 1
                if not v:
                    zero_values.append((d,w))
                if v<0:
                    bad.append((d,w,None,v))
            if d <= 2:
                print(kind,"d",d,"Newton basis binom(w-%d,k)"%a, newton)
        print(kind,"ray certificates",len(degrees),
              "Newton coefficients [negative,zero,positive]",coeff_counts,
              "below-anchor margins",small_counts,"first problem",bad[:1],
              "sample degrees",degrees[:4]+degrees[-2:],
              "ties (d,w)",zero_values[:12],"total",len(zero_values),flush=True)

D = 78
start = monotonic()
certify(cols,D)
print("certification seconds",round(monotonic()-start,2))
```
