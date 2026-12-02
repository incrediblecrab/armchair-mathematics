```python
from collections import Counter
from itertools import product
from math import comb, factorial
from pathlib import Path
import shutil
import subprocess
import tempfile
import sympy as sp

# For a permutation of the 22 elements, forget which copy of each doubled
# step comes first. Over its 512 swaps the nine first-copy choices are uniform.
# The first two completed paths are fixed, say i,j. Relative to treating
# every cycle as unbalanced, a prefix loses rank only in the component
# containing both terminals, and only if that component has no pin or digon.
# Before the third path completes this loss tests balance of i,j; afterwards
# it tests joint balance. Thus the whole prefix-rank sequence has three
# fixed possibilities with weights 1-p_ij, p_ij-p_123, p_123.
# Dual prefix ranks follow by reversing the permutation and complementing.
#
# Flag counts are linear in the prefix-rank distribution: count chains
# A_i of prescribed internal ranks, with A_{k+1}=E, inserting
# A_i <= B_i <= A_{i+1}, rk(B_i)=rk(A_i), with sign (-1)^|B_i-A_i|.
# Summing over B_i forces A_i flat in A_{i+1}, hence globally by induction.
# The resulting nested subset counts are obtained from permutations by
# fixing cut sizes and dividing by the factorial of each block size.
# Consequently B^{-1}Z, and each gamma coefficient, are affine in the
# three pair counts and the joint count (their denominators are fixed).

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=11,L=22,T=1<<L,U=T-1;
int mul[8][8],inv[8],u[L],v[L],gain[L];
struct State {
    array<unsigned char,N> c{},p{};
    int r=0;
    State(){for(int i=0;i<N;i++) c[i]=i;}
    void kill(int a) {
        if(a==N) return;
        ++r;
        for(int i=0;i<N;i++) if(c[i]==a) {c[i]=N;p[i]=0;}
    }
    void add(int e) {
        int a=c[u[e]];
        if(v[e]<0) {kill(a);return;}
        int b=c[v[e]];
        if(a==N || b==N) {kill(a==N?b:a);return;}
        int h=mul[mul[p[u[e]]][gain[e]]][inv[p[v[e]]]];
        if(a==b) {if(h) kill(a);return;}
        ++r;
        for(int i=0;i<N;i++) if(c[i]==b) {c[i]=a;p[i]=mul[h][p[i]];}
    }
};
void ranks(vector<unsigned char> &a,int j,int s,const State &z) {
    if(j<0){a[s]=z.r;return;}
    ranks(a,j-1,s,z);
    State w=z;w.add(j);
    ranks(a,j-1,s|(1<<j),w);
}
void solve(const vector<unsigned char> &a) {
    vector<int> id(T),flat;
    vector<unsigned char> rank;
    vector<pair<int,int>> arcs[L][N];
    int mu=0;
    for(int s=U;s>=0;s--) {
        int r=a[s],missing=U^s,b=missing;
        if(r==N) mu+=__builtin_parity(unsigned(s))?-1:1;
        for(;b;b&=b-1) {
            int z=b&-b;
            if(a[s|z]==r) {id[s]=id[s|z];break;}
        }
        if(b) continue;
        int i=id[s]=flat.size();
        flat.push_back(s);rank.push_back(r);
        for(b=missing;b;b&=b-1) {
            int z=b&-b,j=id[s|z],d=flat[j]^s;
            if((d&-d)==z) arcs[__builtin_ctz(unsigned(z))][r].emplace_back(i,j);
        }
    }
    // Solve B H=Z mod (2^64,x^6). Unsigned wrap is intentional:
    // each final gamma counts a subset of saturated chains, at most (22)_11.
    using W=array<uint64_t,6>;
    int n=flat.size();
    vector<W> h(n),w(n);
    for(int i=0;i<n;i++) {
        int k=N-rank[i];
        if(k<=5) h[i][k]=(k%2?uint64_t(-1):1);
    }
    for(int q=N;q>0;q--) {
        int kmax=min(5,N-q);
        for(int i=0;i<n;i++) w[i]=rank[i]==q?h[i]:W{};
        for(int e=L-1;e>=0;e--) for(int r=0;r<q;r++)
            for(auto [i,j]:arcs[e][r]) for(int k=0;k<=kmax;k++) w[i][k]+=w[j][k];
        for(int i=0;i<n;i++) {
            int d=q-rank[i];
            if(d<=0) continue;
            uint64_t acc=0;
            for(int j=0;j<=5;j++) {
                if(j<=kmax) acc+=w[i][j];
                if(j>d && j-d-1<=kmax) acc-=w[i][j-d-1];
                if(d&1) h[i][j]+=acc; else h[i][j]-=acc;
            }
        }
    }
    assert(a[U]==11 && a[0]==0 && h[id[0]][0]==uint64_t(-mu));
    for(auto x:h[id[0]]) cout<<x<<" ";
    cout<<endl;
}
int main(int argc,char **argv) {
    int m=stoi(argv[1]);string word=argv[2];
    for(int i=0;i<2*m;i++) for(int j=0;j<2*m;j++) {
        int k=(i/2+((i&1)?-(j/2):j/2)+m)%m;
        mul[i][j]=2*k+((i^j)&1);
        if(!mul[i][j]) inv[i]=j;
    }
    int a[]={0,2,0,3,4,5,0,6,7,8,9,10}, b[]={2,1,3,4,5,1,6,7,8,9,10,1};
    int dbl[]={1,1,1,1,1,0,1,1,1,1,0,0};
    int j=0,k=0;
    for(int e=0;e<12;e++) {
        u[j]=a[e];v[j]=b[e];gain[j++]=0;
        if(dbl[e]) {u[j]=a[e];v[j]=b[e];gain[j++]=word.at(k++)=='a'?1:3;}
    }
    assert(j==21 && k==9);u[j]=0;v[j]=-1;
    vector<unsigned char> rk(T),dual(T);
    ranks(rk,L-1,0,State{});
    for(int s=0;s<T;s++) dual[s]=__builtin_popcount(unsigned(s))+rk[U^s]-rk[U];
    solve(rk);solve(dual);
}
"""

def totals(word,m):
    D = Counter({(0,0):1})
    for c in word:
        A = D.copy()
        for (k,h),n in D.items():
            A[(k+(1-2*h)*(c=="b"))%m,h^1] += n
        D = A
    return D

def stats(word,m):
    A,B,C=(totals(w,m) for w in (word[:2],word[2:5],word[5:]))
    return (1, *(sum(n*Y[k] for k,n in X.items()) for X,Y in ((A,B),(A,C),(B,C))),
            sum(n*B[k]*C[k] for k,n in A.items()))

freq=Counter()
representatives={}
for m in (2,3,4):
    for letters in product("ab", repeat=9):
        word="".join(letters)
        z=stats(word,m)
        freq[m,z]+=1
        representatives.setdefault(z,(word,m))

known=[
    ("ababaabab",2,[20369,18724056,803523356,5596838409,7240058751,889732733,
                    14298,12541093,533094400,3690395005,4747042260,580065337]),
    ("ababaabab",3,[20713,19327546,837626796,5879933663,7657666975,946815037,
                    14448,12753465,545068054,3792572029,4902741504,602029569]),
    ("ababaabab",4,[20721,19343682,838686028,5889877607,7673922791,949241205,
                    14454,12763579,545696130,3798368893,4912225280,603460609])]
X=[stats(w,m) for w,m,g in known]
Y=[g for w,m,g in known]
assert sp.Matrix(X).rank()==3
mask=(1<<64)-1
compiler=next(c for c in ("c++","g++","clang++") if shutil.which(c))
with tempfile.TemporaryDirectory() as td:
    cpp,exe=Path(td)/"test.cpp",Path(td)/"test"
    cpp.write_text(src)
    subprocess.run([compiler,"-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    def direct(w,m):
        rows=subprocess.check_output([str(exe),str(m),w],text=True,timeout=80).splitlines()
        gs=[]
        for row in rows:
            h=list(map(int,row.split()))
            assert len(h)==6
            g=[]
            for j in range(6):
                g.append((h[j]-sum(g[i]*comb(10-2*i,j-i) for i in range(j)))&mask)
            assert all(v<=factorial(22)//factorial(11)<2**64 for v in g)
            gs+=g
        assert len(gs)==12
        return gs
    for z,(w,m) in representatives.items():
        if sp.Matrix(X+[z]).rank()>len(X):
            g=direct(w,m)
            print("new independent anchor",w,m,z,g,flush=True)
            X.append(z);Y.append(g)
            if len(X)==5: break
    assert len(X)==5
    C=sp.Matrix(X).inv()*sp.Matrix(Y)
    print("det",sp.Matrix(X).det(),"affine coefficients, rows: 1, pair12, pair13, pair23, joint")
    for row in C.tolist(): print(row)
    for w,m in (("baabbabba",3),("bbabbbaba",4)):
        z=stats(w,m)
        assert direct(w,m)==list(sp.Matrix([z])*C)
        print("extra direct agreement",w,m,z,flush=True)

t=sp.symbols("t")
def variations(v):
    a=[int(sp.sign(y)) for y in v if y]
    return sum(x!=y for x,y in zip(a,a[1:]))

cases={}
for z in representatives:
    g=list(sp.Matrix([z])*C)
    assert all(v.q==1 and v>0 for v in g)
    for side in range(2):
        a=tuple(map(int,g[6*side:6*side+6]))
        P=sp.Poly.from_list(a[::-1],t,domain=sp.QQ)
        Q=P.sqf_part()
        st=Q.sturm()
        vm=variations([f.LC()*(-1)**f.degree() for f in st])
        vz=variations([f.eval(0) for f in st])
        cuts=tuple(sum(a[i]*(-1)**i*b**(5-i) for i in range(6)) for b in (1,2,10,59))
        cases[z,side]=(a,(Q.degree(),vm,vz),cuts)
        if vm-vz<Q.degree():
            print("DEFICIT",representatives[z],side,a,Q.degree(),vm,vz,flush=True)

print("distinct balance statistics overall",len(representatives))
for m in (2,3,4):
    zs=[z for mm,z in freq if mm==m]
    print("m",m,"assignments",sum(freq[m,z] for z in zs),"stats",len(zs))
    for side in (0,1):
        cs=[cases[z,side] for z in zs]
        print(("primal","dual")[side],"distinct",len({a for a,_,_ in cs}),
              "sqf/Sturm",set(s for _,s,_ in cs),
              "signed cut minima",tuple(min((-1)**i*v[i] for _,_,v in cs) for i in range(4)))
```
