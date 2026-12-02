SUCCESS: 1 epochs, 2 sandbox runs.

LOG:
Conjecture 1 is false as stated: for the same fixed B,H, a dense feasible point has power 37/20, while the exact infimum over one-nonzero-per-column solutions is 2. The gap is at least 3/20 and does not depend on whether the unrestricted infimum is attained.

Dense witness: take B=diag(1/2,2/3), H=diag(2,1), Pi=diag(5/4,3/5), Gamma=[[9,5],[4,6]]. The reciprocal source modes 2 and 3/2 are distinct and strictly unstable. With d_i=1/(1+h_i^2*pi_i), equation (23) gives J_rs=sum_i Gamma_ir*Gamma_is*(b_r*b_s-d_i)/(1-b_r*b_s); all denominators are positive, so J is unique. Here d=(1/6,5/8). The entries are J_11=9-8=1, J_12=45/4-21/2=3/4, J_22=25/2-117/10=4/5. Thus det(J)=19/80>0 and J_11>0, proving strict feasibility.

Sparse proof: the two columns use either distinct rows or the same row. On distinct rows J is diagonal, and a column r assigned to row i requires d_i<b_r^2. Assigning columns (1,2) to rows (1,2) therefore requires trace >3/4+5/4=2; reversing the rows requires trace >3+5/16=53/16. On a shared row i with nonzeros x,y and d=d_i, det(J)/(x^2*y^2)=(1-4d)(4-9d)/15-(1-3d)^2/4=(1-d)(1-9d)/60. Since 0<d<=1, positive determinant forces d<1/9, or pi_i>8/h_i^2: power >2 on row 1 or >8 on row 2. This exhausts all four supports. The sparse infimum 2 is sharp: Gamma=I_2 and Pi=diag(3/4+t,5/4+t) are strictly feasible for every t>0. No search for an unrestricted optimizer is needed: even a sparse minimizing sequence cannot match the dense witness.
