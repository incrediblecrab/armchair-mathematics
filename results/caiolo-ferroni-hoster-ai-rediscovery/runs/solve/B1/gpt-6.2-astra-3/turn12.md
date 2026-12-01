```python
from math import comb
from itertools import product
from fractions import Fraction
q=97
m=(q*q+1)//2
p=q**4
l=q**3*(q+1)*(q*q+1)
h=q*q*(q*q+1)*(q*q+q+1)
b=m*q*q*(q*q+1)
u=p*m+comb(m,2)
w=p*comb(m,2)+comb(m,3)
A=[1,p+m,l+u,q*l+2*u,h+w,q*q*h+b+3*w,(q*q+q)*h+q*q*b+3*w,q*(q*q+q)*h+2*q*q*b+6*w]
print("A",A)
c1=A[1]+A[2]+A[4];c2=A[3]+A[5]+A[6];c3=A[7]
print("24D(m) ascending coefficients", [6*c3-8*c2+12*c1-24,11*c3-12*c2+12*c1,6*c3-4*c2,c3])
def square(mask):
 S=[j+1 for j in range(7) if mask>>j&1]
 v=0
 for ds in product(*(range(y-x+1) for x,y in zip([0]+S,S))):
  a=i=j=0
  for da,s in zip(ds,S):
   a+=da;b=s-a
   if a>4 or b>4:break
   if 0<a<4:i|=1<<(a-1)
   if 0<b<4:j|=1<<(b-1)
  else:v+=A[i]*A[j]
 return v
B=[square(i) for i in range(128)]
for j in range(7):
 for i in range(128):
  if i>>j&1:B[i]-=B[i-(1<<j)]
g=[sum(B[127^m] for m in range(64) if m.bit_count()==k and not m&(m<<1)) for k in range(4)]
print("gamma",g)
print("H*", [sum(g[k]*comb(7-2*k,j-k) for k in range(4) if k<=j<=7-k) for j in range(8)])
def sign(x):return int(x>0)-int(x<0)
for a in [-100,-10,-1,Fraction(-1,2),Fraction(-1,10),Fraction(-1,100),0]:
 print(a,sign(sum(v*a**i for i,v in enumerate(g))))
```
