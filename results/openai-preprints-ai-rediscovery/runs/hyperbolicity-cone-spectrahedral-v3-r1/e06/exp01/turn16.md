```python
import itertools as it
import sympy as S

# Rank-two PSD on split axis 0 in the nine-parameter reduced space.
# Normalize z0=1: if z0=0, PSD kills row 0, then rows 1 and 2,
# forcing all eight projected parameters, and hence the RHS, to vanish.
# Write M_ij=<v_i,v_j>. q=v1/2-v0 and r=v2/2-v0 are unit with
# <q,r>=1/2. Use the fixed oblique basis (q,r) of their real plane.
#
# d4=v4-v1 is perpendicular to v1 and v3; d5=v5-v2 to v2 and v3.
# If d4=0, the diagonal of v4 forces z1=1, so v0=-r or r-q.
# If d5=0 the choices are -q or q-r. Otherwise, when v3 != 0,
# both v1 and v2 are parallel to v3; the line through q,r then
# contains -v0, a unit vector, hence -v0 is q or r.
# Finally if v3=0, entries 33 and 23 imply z4=z1+1/2, z5=z2+1/2.
# Thus ||d4||²=z1=||v1||²/4 and <v0,d4>=1/2, and likewise for d5.
# In orthonormal coordinates this forces |sin(angle(v0,q))| and
# |sin(angle(v0,r))| both to be 1/2: v0=±(q+r)/sqrt(3).
c,d,e,f,g = w = S.symbols("c d e f g")
def block(a,b):
    return S.Matrix([
        [1,a,b,c,d,e],
        [a,4*a,-2+2*a+2*b,f,4*a,g],
        [b,-2+2*a+2*b,4*b,-4*a+4*b+4*d-4*e+f,
         -5+2*a+4*b-c+2*d+f/2-g,4*b],
        [c,f,-4*a+4*b+4*d-4*e+f,-4-8*a+8*d+2*f,
         f,-4*a+4*b+4*d-4*e+f],
        [d,4*a,-5+2*a+4*b-c+2*d+f/2-g,f,-1+3*a+2*d,
         -S.Rational(7,2)+a/2+3*b/2-c+2*d+e+f/4],
        [e,g,4*b,-4*a+4*b+4*d-4*e+f,
         -S.Rational(7,2)+a/2+3*b/2-c+2*d+e+f/4,-1+3*b+2*e]
    ])
for i,j in [(-1,0),(0,-1),(-1,1),(1,-1),
            (1/S.sqrt(3),1/S.sqrt(3)),(-1/S.sqrt(3),-1/S.sqrt(3))]:
    a,b = map(S.simplify,(2+2*i+j,2+i+2*j))
    M = block(a,b)
    # Choose two independent vectors among 0,1,2. Check all remaining
    # entries of the Schur complement, equivalent to rank <= 2 here.
    J = next(list(J) for J in it.combinations(range(3),2)
             if S.simplify(M.extract(J,J).det())!=0)
    K = [h for h in range(6) if h not in J]
    H = M.extract(J,J)
    schur = H.det()*M.extract(K,K)-M.extract(K,J)*H.adjugate()*M.extract(J,K)
    eq = [S.expand(schur[k,l]) for k,l in it.combinations_with_replacement(range(4),2)]
    gb = S.groebner(eq,*w,extension=S.sqrt(3),order="lex")
    print("z1,z2",a,b,"Groebner basis:",
          [S.factor(v.as_expr(),extension=S.sqrt(3)) for v in gb.polys],flush=True)
```
