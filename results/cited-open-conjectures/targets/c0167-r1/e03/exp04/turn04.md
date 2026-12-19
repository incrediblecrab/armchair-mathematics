```python
from itertools import product, combinations_with_replacement

# Uniform certificates on the integer ray k >= 20, h = k+s.
# Represent a core attachment as offset j (j vertices) or deficit j (order-j).
K0 = 20
profiles = [(0,j) for j in range(1,10)] + [(1,j) for j in range(10)]

def size(n,A):
    high,j = A
    return n-j if high else j

def nonnegative(poly):
    # All polynomials passed here have degree <= 3. Newton's forward
    # expansion has nonnegative binomial coefficients at every k >= K0.
    z = [poly(k) for k in range(K0,K0+5)]
    for i in range(4):
        if z[0] < 0:
            return False
        z = [v-u for u,v in zip(z,z[1:])]
    assert z == [0]
    return True

def w(k,s,f,A,C,t):
    h=k+s
    a,c=size(k,A),size(h,C)
    K,H=8*k-t,8*h-t
    return t*(8-t)*K*H + 64*f*(a*(K-8*a)*H+c*(H-8*c)*K)

def mode(s,f,A,C):
    def search(ts,top):
        return next((t for t in ts if nonnegative(
            lambda k: w(k,s,f,A,C,8*(k+s)+t if top else t))),0)
    Y = search(range(12-4*s,0,-1),True)
    P = search(range(14,0,-1),False)
    N = -search(range(-14,0),False)
    return Y,P,N  # lower bounds for 8(y-h), 8 lambda_3, -8 lambda_min

def good(s,Y,P,N):
    return 16*Y+P*P+N*N >= 64*(3-s)

for s in (0,1):
    pool=[]
    var_ok=single_ok=0
    for f in range(1,10):
        for A,C in product(profiles,repeat=2):
            k,h=K0,K0+s
            a,c=size(k,A),size(h,C)
            # Each i*(1-i/n) = j - j^2/n is increasing with n at fixed
            # offset/deficit. A value f*sum >= 5 yields a negative mode
            # whose square exceeds 3, independent of the other type.
            if f*(a*(k-a)*h+c*(h-c)*k)>=5*k*h:
                var_ok+=1
                continue
            cert=mode(s,f,A,C)
            if good(s,*cert):
                single_ok+=1
            else:
                pool.append((f,A,C,cert))
    print("order difference",s,"variance, one-type, left",var_ok,single_ok,len(pool))
    print("uncertified single types",pool)
    remaining=combined=0
    for (f,A,C,m),(g,B,D,n) in combinations_with_replacement(pool,2):
        Y,P,N=map(max,zip(m,n))
        if good(s,Y,P,N):
            continue
        remaining+=1
        # The normalized sum of all gateways, together with the two
        # normalized constant core vectors, gives at least the one-type
        # CORE-MEANS Perron bound with f+g copies when counts match.
        # This compression omits core contrasts: use the means test,
        # not w, which would incorrectly retain those contrasts.
        if (A,C)==(B,D):
            def perron(k,t):
                h=k+s
                a,c=size(k,A),size(h,C)
                # q=h+t/8: (f+g)*(a²/[k(q-k)]+c²/[h(q-h)]) >= q-1
                return (64*(f+g)*(a*a*h*t+c*c*k*(8*s+t))
                        -(8*h+t-8)*k*h*(8*s+t)*t)
            YY=next((t for t in range(12-4*s,0,-1)
                     if nonnegative(lambda k:perron(k,t))),0)
            if good(s,max(Y,YY),P,N):
                combined+=1
                print("two-type certificate:",f,g,A,C,"scaled bounds",max(Y,YY),P,N)
                continue
        print("REMAINING",f,A,C,m,g,B,D,n)
    print("pairs needing combined test",remaining,"certified by combined means",combined)
```
