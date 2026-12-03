```python
from math import comb
from collections import Counter
from sympy.polys.galoistools import gf_irreducible_p
from sympy.polys.domains import ZZ

class F3d:
    def __init__(self,d):
        self.q = q = 3**d
        self.digits = [tuple((i//3**j)%3 for j in range(d)) for i in range(q)]
        self.neg = [sum((-x)%3 * 3**j for j,x in enumerate(v)) for v in self.digits]
        for c in range(1,q):
            f = self.digits[c]
            if not f[0] or not gf_irreducible_p([1,*reversed(f)],3,ZZ):
                continue
            exp, x = [], 1
            while not exp or x != 1:
                exp.append(x)
                v = self.digits[x]
                x = sum(((v[j-1] if j else 0)-v[-1]*f[j])%3 * 3**j for j in range(d))
            if len(exp) == q-1:
                break
        assert len(exp) == q-1
        self.modulus = (*f,1)
        self.E = exp*2
        self.log = [None]*q
        for i,x in enumerate(exp):
            self.log[x] = i
        self.E[0] = 1

    def add(self,x,y):
        return sum((a+b)%3*3**i for i,(a,b) in enumerate(zip(self.digits[x],self.digits[y])))
    def sub(self,x,y):
        return self.add(x,self.neg[y])
    def mul(self,x,y):
        return self.E[self.log[x]+self.log[y]] if x and y else 0
    def div(self,x,y):
        assert y
        return self.E[(self.log[x]-self.log[y])%(self.q-1)] if x else 0
    def sum(self, terms):
        t = 0
        for x in terms:
            t = self.add(t,x)
        return t

def rp(K,b):
    add,sub,mul,div = K.add,K.sub,K.mul,K.div
    h,der = add(b,1),add(b,2)
    assert b and h and der
    c = [1]
    def coeff(j):
        lin = K.sum(mul(x,comb(10,j-i)%3) for i,x in enumerate(c) if 0<=j-i<=10)
        quad = K.sum(mul(x,y) for i,x in enumerate(c) for s,y in enumerate(c) if j-i-s in (0,1))
        return add(int(j==0),sub(mul(b,lin),mul(h,quad)))
    for j in range(1,9):
        c.append(div(coeff(j),der))
    assert not any(coeff(j) for j in range(9))
    cy = [K.sum(mul(c[j],(comb(j,i)*(-1)**(j-i))%3) for j in range(i,9)) for i in range(9)]
    A = [comb(9,i)*(-1)**i % 3 for i in range(10)]
    P = [K.neg[mul(h,x)] for x in cy]+[b]
    rev = []
    for j in range(19,0,-1):
        dst,src = (P,A) if j%2 else (A,[0]+P)
        assert len(src)==len(dst)
        if not src[-1] or not dst[-1]:
            return j,None
        w = div(dst[-1],src[-1])
        rev.append(w)
        dst[:] = [sub(x,mul(w,y)) for x,y in zip(dst,src)]
        assert dst.pop()==0
    assert A==[1] and P==[]
    return 0,rev[::-1]

def replay(K,w,h,k):
    full = w+[K.mul(x,h) if i%2 else K.div(x,h) for i,x in enumerate(w)]
    assert len(full)==38 and all(full)
    L,R=[0]*(k+1),[0]*(k+1)
    seen=[set(),set()]
    for t,x in enumerate(full):
        s=t%2
        m,f=(R,L) if s else (L,R)
        m[0]=K.add(m[0],x)
        for i in range(2,k+1):
            rhs=K.mul(R[0],L[i-2]) if i%4>=2 else K.mul(L[0],R[i-2])
            m[i]=K.sub(rhs,f[i])
            if i==2 and not s:
                L[1]=L[2]
        assert L[1]==L[2] and R[1]==0
        assert all(K.add(L[i],R[i])==(K.mul(R[0],L[i-2]) if i%4>=2 else K.mul(L[0],R[i-2])) for i in range(2,k+1))
        seen[s].add(tuple(m))
    cert=(not any(L) and not any(R),*(len(v) for v in seen))
    assert cert==(True,19,19)
    return cert

for d in (2,3,5,7):
    K=F3d(d)
    failures=Counter()
    for b in range(3,min(K.q,48)):
        j,w=rp(K,b)
        if w is None:
            failures[j]+=1
            continue
        h=K.add(b,1)
        print("q,modulus(low first),b,h =",K.q,K.modulus,b,h)
        print("half (base-3 polynomial digits) =",w)
        print("replay k=33,34 =",[replay(K,w,h,k) for k in (33,34)])
        break
    print("q, illegal peels by first failing step =",K.q,dict(failures),flush=True)
```
