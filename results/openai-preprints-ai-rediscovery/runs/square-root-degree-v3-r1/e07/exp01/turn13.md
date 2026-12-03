```python
# Separate the trimmed Chebyshev lift from the collision kernel by an odd cut
# with unrestricted integer coefficients. Two distinguished coordinates carry
# an alternating square. On the other n-2 coordinates use an integer signed
# measure whose marginal on ANY d-2 coordinates is the indicator of layer j.
# The resulting cut is delta_(all plus) +/- square x measure (total mass 1).
from fractions import Fraction as Q
from math import comb

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def best_layer(d):
    # For d=3 mod 6, <g(all plus),g(x)> = -T_d(t/2), t=mean(x).
    # In p=(1-t)/2, 2T_{k+1}=(1-2p)*2T_k-2T_{k-1}.
    a,b=[2],[1,-2]
    for k in range(1,d):
        v=b+[0]
        for i,x in enumerate(b): v[i+1]-=2*x
        for i,x in enumerate(a): v[i]-=x
        a,b=b,v
    m=d-2
    # Second derivative w.r.t. t, then power coefficients -> Bernstein of degree m.
    h=[Q(-b[k+2]*(k+2)*(k+1),8*C(m,k)) for k in range(m+1)]
    beta=[sum(C(j,k)*h[k] for k in range(j+1)) for j in range(m+1)]
    j=max(range(1,m+1),key=lambda j:abs(beta[j]))
    return j,beta[j]

def exact_cut(d,n,j):
    m,N=d-2,n-2
    # Möbius inversion on symmetric upper moments. These are signed masses
    # per word, all integers, zero on layers above m.
    b=[0]*(m+1)
    for k in reversed(range(m+1)):
        b[k]=C(m-k,j-k)-sum(C(N-k,l-k)*b[l] for l in range(k+1,m+1))
    assert all(sum(C(N-r,k-h)*b[k] for k in range(h,m+1))==C(m-r,j-h)
               for r in range(m+1) for h in range(r+1))
    # g(x)=-U_(d-2)(t/2)*u+U_(d-1)(t/2)*v_x, <u,v_x>=t/2.
    # Dg=A*u + (Cr,Cr,Cb,...,Cb,0)/sqrt(n).
    A=Cr=Cb=Q(0)
    for k in range(m+1):
        for h in range(3):
            mass=C(N,k)*b[k]*C(2,h)*(-1)**h
            t=1-Q(2*(k+h),n)
            prev,cur=0,1
            for _ in range(d-1):
                prev,cur=cur,t*cur-prev
            A-=mass*prev
            Cr+=mass*cur*(1-h)
            Cb+=mass*cur*(1-Q(2*k,N))
    vbar=(2*Cr+N*Cb)/n
    dot=-A-vbar/2
    norm=A*A+A*vbar+(2*Cr**2+N*Cb**2)/n
    sg=1 if dot<0 else -1
    lift_slack=2*sg*dot+norm
    # Hash by d iid coordinates. D projects to zero unless both marked axes
    # were observed. If r bulk axes were seen, the projected mass at a bulk
    # word of weight h is binom(m-r,j-h), times the two marked-axis signs.
    onto=[1]+[0]*d
    for _ in range(d):
        onto=[0]+[k*(onto[k]+onto[k-1]) for k in range(1,d+1)]
    numer=0
    for r in range(m+1):
        sq=4*sum(C(r,h)*C(m-r,j-h)**2 for h in range(r+1))
        numer+=C(N,r)*onto[r+2]*(sq+2*sg*C(m-r,j))
    collision_slack=Q(numer,n**d)
    assert collision_slack>=0 and norm>=0
    if lift_slack>=0: return Q(1)
    return collision_slack/(collision_slack-lift_slack)

for d in (3,9,15,21,33,45,63,93,123):
    j,beta=best_layer(d)
    R=abs(beta)/((d-1)*d)
    # As n -> infinity, n² times collision slack -> 4(d)_2 binom(d-2,j);
    # n² times lift slack -> -8 binom(d-2,j)*|beta_j|.
    cap=1/(1+2*R)
    print("d",d,"j",j,"|Bernstein(F'')|/(d)_2",float(R),
          "limiting allowed lift weight",float(cap),flush=True)
    if d<=45:
        n=10**30
        actual=exact_cut(d,n,j)
        print("  finite n=10^30 exact rational cut: allowed lift weight",
              float(actual),"asymptotic relative error",float(abs(actual/cap-1)),flush=True)
```
