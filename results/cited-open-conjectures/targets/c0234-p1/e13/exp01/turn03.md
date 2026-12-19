```python
from itertools import product
from random import Random
from fractions import Fraction
from math import comb, gcd, prod
from sympy import factorint

# Find an input for the same doubling map in the small characteristic-3
# fields where the rational-function recipe may have no legal specialization.
# For F9, the digit a+3*b represents a+b*T, with T^2=-1.
def small_seed(q):
    E = range(q)
    def enc(a,b):
        return a%3 + 3*(b%3)
    add = [[enc(x%3+y%3, x//3+y//3) for y in E] for x in E]
    mul = [[enc((x%3)*(y%3)-(x//3)*(y//3),
                (x%3)*(y//3)+(x//3)*(y%3)) for y in E] for x in E]
    neg = [enc(-x%3,-(x//3)) for x in E]

    def W(w):
        A,B,C,D = [[0]*(len(w)+1) for _ in range(4)]
        A[0] = D[0] = 1
        for j,a in enumerate(w):
            pairs = ((B,A),(D,C)) if j%2 == 0 else ((A,B),(C,D))
            for dest,src in pairs:
                for i in range(j+1):
                    dest[i+1] = add[dest[i+1]][mul[a][src[i]]]
        return A,B,C,D

    def replay(word,k):
        L,R = [0]*(k+1),[0]*(k+1)
        left,right = [tuple(L)],[tuple(R)]
        for j,a in enumerate(word):
            assert a
            target,fixed,hist = (L,R,left) if j%2==0 else (R,L,right)
            target[0] = add[target[0]][a]
            for i in range(2,k+1):
                rhs = mul[R[0]][L[i-2]] if i%4 in (2,3) else mul[L[0]][R[i-2]]
                target[i] = add[rhs][neg[fixed[i]]]
                if not j%2 and i==2:
                    L[1] = L[2]
            hist.append(tuple(target))
        assert not any(L+R)
        assert len(set(left[:-1])) == len(set(right[:-1])) == 22
        return (22,22)

    rng = Random(1122)
    tails = (product(range(1,3),repeat=8) if q==3 else
             (tuple(rng.randrange(1,q) for _ in range(8)) for _ in range(100000)))
    for trial,tail in enumerate(tails,1):
        prefix = (1,1)+tail
        A,B,C,D = W(prefix)
        for h in range(1,q):
            a = neg[add[B[1]][mul[h][C[1]]]]
            if not a or any(add[add[B[i]][mul[a][A[i-1]]]][mul[h][C[i]]]
                            for i in (3,5,7,9)):
                continue
            w = prefix+(a,)
            _,B,C,_ = W(w)
            b = B[11]
            assert b and all(not add[B[i]][mul[h][C[i]]] for i in range(11))
            v = []
            for j,u in enumerate(w):
                s = 1 if not j%2 else neg[1]
                d = u if not j%2 else mul[h][u]
                v.extend((s,mul[s][d]))
            A,_,_,D = W(v)
            c = b
            for _ in range(5):
                c = mul[c][h]
            assert [add[x][neg[y]] for x,y in zip(A,D)] == [0]*22+[c]
            word = v+[neg[x] for x in v]
            print("F",q,"prefixes tested",trial,"w",w,"h,b,c",(h,b,c),
                  "Eq(1) k=39,40",replay(word,39),replay(word,40))
            return True
    print("F",q,"no legal normalized half in",trial,"prefixes tested")
    return False

if not small_seed(3):
    assert small_seed(9)

# Print the rational certificates themselves, along with their exact
# reduction obstructions, so the final report can omit the seed generator.
G = 0
for t in (-3,1,2,3):
    b = Fraction(t)
    h = b+1
    c = [Fraction(1)]
    for j in range(1,5):
        e = b*sum(comb(6,j-i)*c[i] for i in range(j))
        e -= h*sum(c[i]*c[l] for i in range(j) for l in range(j)
                   if i+l in (j,j-1))
        c.append(e/(b+2))
    A = [Fraction((-1)**j*comb(5,j)) for j in range(6)]
    P = [-h*sum(c[i]*comb(i,j)*(-1)**(i-j) for i in range(j,5))
         for j in range(5)] + [b]
    rev = []
    for j in range(11,0,-1):
        if j%2:
            a = P[-1]/A[-1]
            P = [s-a*u for s,u in zip(P,A)]
            assert P.pop()==0
        else:
            a = A[-1]/P[-1]
            A = [A[0]]+[s-a*u for s,u in zip(A[1:],P)]
            assert A.pop()==0
        rev.append(a)
    w = rev[::-1]
    N = prod(abs(u.numerator)*u.denominator for u in w+[b,h])
    G = gcd(G,N)
    print("b =",t,"w =",",".join(map(str,w)),"bad primes =",sorted(factorint(N)))
print("gcd =",G,"=",factorint(G))
```
