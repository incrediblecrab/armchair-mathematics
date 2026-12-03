```python
import sympy as S

Q, root = S.Rational, S.sqrt
def g(x):
    return root(x)/2 + 2/root(x)

# Audit the level allocation with a separate envelope that is monotone
# in d_v. No enumeration or upper bound on the other degrees is needed.
u, V = S.symbols("u V", positive=True)
# u=sqrt(larger padded endpoint degree / smaller one),
# V=sqrt(M_i/4) >= u >= 1 at either endpoint.
assert S.simplify(V+1/V-u-1/u-(V-u)*(1-1/(u*V))) == 0
# Thus the two endpoint charges 1/(c_x*g(M_i)) fit on each edge,
# where c_x=max(4,b_x). Missing charges cost at most (4-b_x)_+/8.

t = 1/root(2)
for b in range(2, 6):
    dummy = Q(max(4-b, 0), 8)
    short = (1-t/2)/root(b+1) - dummy
    long = t+t/(2*root(b+1)) - dummy
    assert short > Q(1,40)
    assert long > Q(3,5)+Q(1,40)
assert t > Q(3,5)
assert (g(5)-2)/2 < Q(1,40)
assert g(6)-2 < (root(3)-root(2))/2

# For Y>=X>=4, g(Y)-g(X) <= (sqrt(Y)-sqrt(X))/2. Also
# sqrt(X+e)-sqrt(X)=e/(sqrt(X+e)+sqrt(X)), decreasing in X.
# In a window containing level 1, insert its excess d-2 FIRST;
# it pays g(d+3)-2. Every other excess e=s-2 then pays at most
# (sqrt(s)-sqrt(2))/2. In a nonflat window without level 1, start
# the first excess at s=3 using the g(6) check above.
# Flat windows are paid for by one armed vertex in their own level.
assert root(2) > Q(5,4)  # five ordinary charges of coefficient <=1/2

# Level 1 pays in levels 0..3, total coefficient <=1/4+3/2.
# Its net credit F(d)=sqrt(2d)-2-(7/4)*(g(d+3)-2)
# exceeds F(8) for d>8, since g(d+3)-g(11)<=(sqrt(d)-sqrt(8))/2.
assert root(2) > Q(7,8)
F8 = S.simplify(root(16)-2-Q(7,4)*(g(11)-2))
assert S.simplify(F8-(Q(11,2)-105/(8*root(11)))) == 0
assert 32**2*11 - 105**2 == 239  # F8 > 3/2
print("unbounded envelope minimum F(8) =", F8)
for flag in (0, 1):
    margin = S.simplify(F8 + Q(3,5)*flag - (1+flag))
    print("d>=8, long flag", flag, ": R-r >=", margin,
          ">", Q(1,2)-Q(2,5)*flag)
    assert margin > Q(1,2)-Q(2,5)*flag
print("together with the 3/8 deletion bound for d=6,7: no uncovered profile")
```
