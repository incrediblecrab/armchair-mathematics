```python
import sympy as s
m,r=s.symbols('m r',real=True,nonzero=True)
f,h,d,e,fp,hp,dp=s.symbols('f h d e fp hp dp')
S=1-m*m
P=lambda j:s.legendre(j,m)
Yt=S*P(2).diff(m,2)-m*P(2).diff(m)
avg=lambda q:sum(v/(n[0]+1) for n,v in s.Poly(q,m).terms() if n[0]%2==0)
def modal(Ar,negAt_sin):
    out={}
    for j in (0,2,4,6):
        a=s.factor((2*j+1)*avg(Ar*P(j)))
        b=s.factor((2*j+1)*avg(negAt_sin*S*P(j).diff(m))/(j*(j+1))) if j else s.Integer(0)
        out[j]=(a,b)
    assert s.expand(sum(a*P(j) for j,(a,b) in out.items())-Ar)==0
    assert s.expand(sum(b*P(j).diff(m) for j,(a,b) in out.items())-negAt_sin)==0
    return out
# A=(u.grad)u = sum a_j P_j er + b_j (d_theta P_j) etheta + Aphi ephi.
core=modal(f*fp*P(2)**2+(f*h-h*h)*S*P(2).diff(m)**2/r-d*d*S/r,
           f*(hp+h/r)*P(2)*P(2).diff(m)+h*h/r*P(2).diff(m)*Yt+m*d*d/r)
tor=modal(-S*(d+e*m*m)**2/r,m*(d+e*m*m)**2/r)
print('core and meridional shell acceleration modes (set d=0 on shell)')
for j,ab in core.items(): print(j,*ab)
print('Aphi/sin(theta):',s.collect(s.expand(f*(dp+d/r)*P(2)-2*h*d*m*P(2).diff(m)/r),m))
print('pure swirl acceleration: interior pressure source a_j-j*b_j')
for j,(a,b) in tor.items(): print(j,s.factor(a-j*b))
# Radial Green formula uses integrals of s^(j+1)(a+(j+1)b) below r
# and s^(-j)(a-j*b) above r. Check the local term of its derivative.
j,a,b=s.symbols('j a b')
print("p'_j local term",s.factor((-j*(a+(j+1)*b)-(j+1)*(a-j*b))/(2*j+1)))
```

