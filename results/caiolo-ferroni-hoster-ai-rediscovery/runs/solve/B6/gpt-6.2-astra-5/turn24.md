```python
import sympy as s
t,n,h=s.symbols('t n h')
def U(d):
    return sum((-t)**j*s.binomial(d-j,j) for j in range(d//2+1))
def B(n,k):return s.prod(n-i for i in range(k))/s.factorial(k)
def F(k,n,last=False):
    if k==0:return 1
    return s.expand(sum((-1)**(k-i+1)*U(k-i-int(last))*B(n,i)*F(i,i) for i in range(k)))
print('hyperplane term',s.collect(F(4,h),t))
print('rest',s.collect(F(5,n,True)-B(n,4)*F(4,4),t))
print('hyperplane binomial basis',[s.expand(sum((-1)**(i-j)*s.binomial(i,j)*F(4,j) for j in range(i+1))) for i in range(5)])
print('rest binomial basis', [s.expand((-1)**(6-i)*U(4-i)*F(i,i)) for i in range(4)])
```

