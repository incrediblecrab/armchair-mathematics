```python
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import shutil
import subprocess
import tempfile
import sympy as sp

src = r"""
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=11, L=22, T=1<<L, ALL=T-1;
using Wide=__int128;
using Poly=array<Wide,N+1>;
int mult[8][8], invg[8];
struct Edge {int u,v,g;};
array<Edge,L> edges;
int startbit[12], width[12];

struct State {
    array<unsigned char,N> c{},p{};
    int rank=0;
    State(){for(int i=0;i<N;i++) c[i]=i;}
    void kill(int a) {
        if(a==N) return;
        ++rank;
        for(int i=0;i<N;i++) if(c[i]==a) {c[i]=N; p[i]=0;}
    }
    void add(Edge e) {
        int a=c[e.u];
        if(e.v<0) {kill(a); return;}
        int b=c[e.v];
        if(a==N || b==N) {kill(a==N?b:a); return;}
        int shift=mult[mult[p[e.u]][e.g]][invg[p[e.v]]];
        if(a==b) {if(shift) kill(a); return;}
        ++rank;
        for(int i=0;i<N;i++) if(c[i]==b) {c[i]=a; p[i]=mult[shift][p[i]];}
    }
};
void ranks(vector<unsigned char> &tab, int j, int mask, const State &s) {
    if(j<0) {tab[mask]=s.rank;return;}
    ranks(tab,j-1,mask,s);
    State t=s; t.add(edges[j]); ranks(tab,j-1,mask|(1<<j),t);
}
void number(Wide a) {
    if(a<0){cout<<'-';a=-a;}
    if(a>=10) number(a/10);
    cout<<int(a%10);
}
void invert(const vector<unsigned char> &rk) {
    vector<int> id(T), flat;
    vector<unsigned char> level;
    vector<pair<int,int>> arcs[L][N];
    long long mu=0;
    for(int s=ALL;s>=0;--s) {
        int r=rk[s], missing=ALL^s;
        if(r==N) mu+=(__builtin_parity(unsigned(s))?-1:1);
        int b=missing;
        for(;b;b&=b-1) {
            int bit=b&-b;
            if(rk[s|bit]==r) {id[s]=id[s|bit];break;}
        }
        if(b) continue;
        int i=id[s]=int(flat.size());
        flat.push_back(s); level.push_back(r);
        for(b=missing;b;b&=b-1) {
            int bit=b&-b, j=id[s|bit], diff=flat[j]^s;
            assert(level[j]==r+1 && (flat[j]&s)==s);
            if((diff&-diff)==bit)
                arcs[__builtin_ctz(unsigned(bit))][r].emplace_back(i,j);
        }
    }
    // Solve B H=Z one rank at a time. Propagating through covers in
    // decreasing label order counts each comparable target exactly once.
    const int n=flat.size();
    vector<Poly> h(n), w(n);
    for(int i=0;i<n;i++) {
        int k=N-level[i];
        h[i][k]=(k%2?-1:1);
    }
    for(int q=N;q>0;q--) {
        for(int i=0;i<n;i++) w[i]=level[i]==q?h[i]:Poly{};
        for(int e=L-1;e>=0;e--)
            for(int r=0;r<q;r++)
                for(auto [i,j]:arcs[e][r])
                    for(int k=0;k<=N-q;k++) w[i][k]+=w[j][k];
        for(int i=0;i<n;i++) {
            int d=q-level[i];
            if(d<=0) continue;
            for(int k=0;k<=N-q;k++) {
                Wide v=(d%2?w[i][k]:-w[i][k]);
                for(int l=0;l<=d;l++) h[i][k+l]+=v;
            }
        }
    }
    auto &ans=h[id[0]];
    assert(rk[0]==0 && rk[ALL]==N && ans[N]==0 && ans[0]==-mu);
    cout<<" "<<n;
    for(int j=0;j<N;j++) {cout<<" ";number(ans[j]);}
    cout<<endl;
}
int main(int argc,char** argv) {
    assert(argc==3);
    int m=stoi(argv[1]); string word=argv[2];
    for(int i=0;i<2*m;i++) for(int j=0;j<2*m;j++) {
        int k=(i/2+((i&1)?-j/2:j/2)+m)%m;
        mult[i][j]=2*k+((i^j)&1);
        if(mult[i][j]==0) invg[i]=j;
    }
    const int u[]={0,2,0,3,4,5,0,6,7,8,9,10};
    const int v[]={2,1,3,4,5,1,6,7,8,9,10,1};
    const int dbl[]={1,1,1,1,1,0,1,1,1,1,0,0};
    int j=0,h=0;
    for(int e=0;e<12;e++) {
        startbit[e]=j; width[e]=1+dbl[e];
        edges[j++]={u[e],v[e],0};
        if(dbl[e]) edges[j++]={u[e],v[e],word.at(h++)=='a'?1:3};
    }
    assert(j==21 && h==9);
    edges[j]={0,-1,0};
    vector<unsigned char> rk(T),dual(T);
    ranks(rk,L-1,0,State{});
    int balanced=0;
    for(int s=0;s<512;s++) {
        int mask=0,k=0;
        for(int e=0;e<12;e++) {
            int take=width[e]==2?((s>>k++)&1):0;
            mask|=1<<(startbit[e]+take);
        }
        assert(rk[mask]==10 || rk[mask]==11);
        balanced+=rk[mask]==10;
    }
    cout<<"balanced "<<balanced<<endl;
    for(int s=0;s<T;s++)
        dual[s]=__builtin_popcount(unsigned(s))+rk[ALL^s]-rk[ALL];
    cout<<"primal";invert(rk);
    cout<<"dual";invert(dual);
}
"""

def path_totals(word, m):
    ans = Counter()
    for chosen in product((False, True), repeat=len(word)):
        k, parity = 0, 0
        for use, c in zip(chosen, word):
            if use:
                k = (k + (-1)**parity * (c == "b")) % m
                parity ^= 1
        ans[k, parity] += 1
    return ans

def variations(values):
    signs = [sp.sign(v) for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

t = sp.symbols("t")
compiler = next(c for c in ("c++", "g++", "clang++") if shutil.which(c))
with tempfile.TemporaryDirectory() as td:
    cpp, exe = Path(td)/"test.cpp", Path(td)/"test"
    cpp.write_text(src)
    subprocess.run([compiler,"-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    for words in (("ab","aba","abab"), ("ab","aab","aabb")):
        for m in (2,3,4):
            rows = subprocess.check_output([str(exe),str(m),"".join(words)],
                                           text=True,timeout=80).splitlines()
            A,B,C = (path_totals(w,m) for w in words)
            joint = sum(n*B[k]*C[k] for k,n in A.items())
            assert rows[0] == "balanced "+str(joint)
            pair = tuple(sum(n*Y[k] for k,n in X.items()) for X,Y in ((A,B),(A,C),(B,C)))
            print("/".join(words), "m",m,"pair counts",pair,"joint",joint,flush=True)
            for row in rows[1:]:
                side, flats, *coeff = row.split()
                h = list(map(int,coeff))
                assert len(h)==11 and h==h[::-1]
                g = []
                for j in range(6):
                    g.append(h[j]-sum(g[i]*comb(10-2*i,j-i) for i in range(j)))
                P = sp.Poly.from_list(g[::-1],t,domain=sp.QQ)
                Q = P.sqf_part()
                seq = Q.sturm()
                vm = variations([f.LC()*(-1)**f.degree() for f in seq])
                vz = variations([f.eval(0) for f in seq])
                cuts = tuple(int(sp.sign(P.eval(-sp.Rational(1,b)))) for b in (1,2,10,59))
                print(side,flats,"gamma",g,"sqf",Q.degree(),"Sturm",(vm,vz),"cuts",cuts,flush=True)
```
