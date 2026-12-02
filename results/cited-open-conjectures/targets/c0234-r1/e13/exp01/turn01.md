```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using U = uint8_t;
U A[9][9], S[9][9], M[9][9], I[9];
int qpow[7]={1,9,81,729,6561,59049,531441};

struct P {
    int n=-1;
    array<U,28> c{};
    void trim(){while(n>=0 && !c[n]) --n;}
};
P term(int n,int a=1){P p;if(a){p.n=n;p.c[n]=a;}return p;}
P decode(int v){P p;while(v){p.c[++p.n]=v%9;v/=9;}return p;}
int encode(const P& p){int v=0;for(int i=p.n;i>=0;--i)v=9*v+p.c[i];return v;}
bool operator==(const P& a,const P& b){
    return a.n==b.n && equal(a.c.begin(),a.c.begin()+a.n+1,b.c.begin());
}
P operator+(const P& a,const P& b){
    P r;r.n=max(a.n,b.n);for(int i=0;i<=r.n;++i)r.c[i]=A[a.c[i]][b.c[i]];
    r.trim();return r;
}
P operator-(const P& a,const P& b){
    P r;r.n=max(a.n,b.n);for(int i=0;i<=r.n;++i)r.c[i]=S[a.c[i]][b.c[i]];
    r.trim();return r;
}
P scale(P a,int v){
    if(!v)return P{};
    for(int i=0;i<=a.n;++i)a.c[i]=M[a.c[i]][v];
    return a;
}
P operator*(const P& a,const P& b){
    P r;if(a.n<0 || b.n<0)return r;
    r.n=a.n+b.n;assert(r.n<28);
    for(int i=0;i<=a.n;++i)if(a.c[i])
        for(int j=0;j<=b.n;++j)r.c[i+j]=A[r.c[i+j]][M[a.c[i]][b.c[j]]];
    return r;
}
P quo(P a,const P& b,P& rem){
    assert(b.n>=0);P h;
    while(a.n>=b.n){
        int j=a.n-b.n,t=M[a.c[a.n]][I[b.c[b.n]]];
        h.c[j]=t;h.n=max(h.n,j);
        for(int k=0;k<=b.n;++k)a.c[j+k]=S[a.c[j+k]][M[t][b.c[k]]];
        a.trim();
    }
    rem=a;return h;
}
P mod(const P& a,const P& b){P r;quo(a,b,r);return r;}
P exact(const P& a,const P& b){P r;P h=quo(a,b,r);assert(r.n<0);return h;}
const P one=term(0),x=term(1),x6=term(6);
P power(P a,int e,const P& p){
    a=mod(a,p);P r=one;
    while(e){if(e&1)r=mod(r*a,p);e>>=1;if(e)a=mod(a*a,p);}
    return r;
}
P inverse(P a,const P& p){
    P r=p,t=mod(a,p),u,v=one;
    while(t.n>=0){
        P h;P q=quo(r,t,h);P w=u-q*v;
        r=t;t=h;u=v;v=w;
    }
    assert(r.n==0);return mod(scale(u,I[r.c[0]]),p);
}
P numerator(const P& d){return one+x*(x6-d)*d;}

long long ramified[7]{},singular_tests=0,singular_lifts=0;
vector<int> prime_roots(const P& p){
    int size=qpow[p.n];
    P h=mod(x6,p),delta=mod(h*h+inverse(x,p),p);
    if(delta.n<0){++ramified[p.n];return {encode(scale(h,2))};}
    if(!(power(delta,(size-1)/2,p)==one))return {};
    int odd=size-1,m=0;
    while(!(odd&1)){odd/=2;++m;}
    // 1+omega is nonsquare in F9 and remains so in odd extensions.
    int v=(p.n%2 ? 4 : 9);
    while(v<size && power(decode(v),(size-1)/2,p)==one)++v;
    assert(v<size);
    P c=power(decode(v),odd,p),t=power(delta,odd,p),w=power(delta,(odd+1)/2,p);
    while(!(t==one)){
        int j=0;P y=t;
        while(!(y==one)){y=mod(y*y,p);++j;assert(j<m);}
        P b=c;for(int k=0;k<m-j-1;++k)b=mod(b*b,p);
        w=mod(w*b,p);c=mod(b*b,p);t=mod(t*c,p);m=j;
    }
    assert(mod(w*w,p)==delta);
    return {encode(scale(h+w,2)),encode(scale(h-w,2))};
}

P embed(const P& a,int shift){
    P z;
    for(int i=0;i<=a.n;++i)z.c[shift+2*i]=a.c[i];
    if(a.n>=0)z.n=shift+2*a.n;
    return z;
}
void shear_sub(P& a,const P& b,int h){
    if(b.n<0)return;
    for(int i=0;i<=b.n;++i)a.c[i+1]=S[a.c[i+1]][M[h][b.c[i]]];
    a.n=max(a.n,b.n+1);a.trim();
}
long long depths[27]{};
bool peel(const P& B,const P& d,const P& E,array<int,26>& word){
    P a=one+term(26)-embed(d,14),b=embed(B,13);
    P c=embed(E,13),f=one+embed(d,14);
    for(int j=26;j>=1;--j){
        P &target=(j&1)?b:a,&donor=(j&1)?a:b;
        if(target.n!=j || donor.n!=j-1)return false;
        int h=M[target.c[j]][I[donor.c[j-1]]];assert(h);
        word[j-1]=h;
        shear_sub(target,donor,h);
        if(j&1)shear_sub(f,c,h);else shear_sub(c,f,h);
        ++depths[27-j];
    }
    return a==one && b.n<0 && c.n<0 && f==one;
}

using V=array<int,23>;
void replay(const array<int,26>& word){
    const V zero{};V l{},r{};array<V,26> vs;
    for(int j=0;j<26;++j){
        V& v=(j&1)?r:l;
        v[0]=A[v[0]][word[j]];
        for(int i=2;i<=22;++i){
            int rhs=(i%4>=2)?M[r[0]][l[i-2]]:M[l[0]][r[i-2]];
            v[i]=S[rhs][(j&1)?l[i]:r[i]];
            if(i==2 && !(j&1))l[1]=l[2];
        }
        vs[j]=v;
    }
    assert(l==zero && r==zero);
    for(int j=0;j<26;++j){
        for(int k=j+2;k<26;k+=2)assert(vs[j]!=vs[k]);
        assert(vs[j]!=vs[(j+2)%26]);
        const V& L=(j&1)?vs[(j+1)%26]:vs[j];
        const V& R=(j&1)?vs[j]:vs[(j+1)%26];
        assert(L[1]==L[2] && R[1]==0);
        for(int i=2;i<=22;++i){
            int rhs=(i%4>=2)?M[R[0]][L[i-2]]:M[L[0]][R[i-2]];
            assert(A[L[i]][R[i]]==rhs);
        }
    }
}
void printpoly(const char* label,const P& p){
    cout<<label;for(int i=0;i<=p.n;++i)cout<<" "<<int(p.c[i]);cout<<"\n";
}

int main(){
    for(int i=0;i<9;++i)for(int j=0;j<9;++j){
        int a=i%3,b=i/3,c=j%3,d=j/3;
        A[i][j]=(a+c)%3+3*((b+d)%3);
        S[i][j]=(a-c+3)%3+3*((b-d+3)%3);
        M[i][j]=(a*c-b*d+6)%3+3*((a*d+b*c)%3);
        if(M[i][j]==1)I[i]=j;
    }
    vector<int> factor(2*qpow[6]);
    for(int g=1;g<=3;++g)for(int pc=qpow[g];pc<2*qpow[g];++pc){
        if(pc%9==0 || factor[pc])continue;
        P p=decode(pc);
        for(int j=1;j<=6-g;++j)for(int qc=qpow[j];qc<2*qpow[j];++qc){
            if(qc%9==0)continue;
            int k=encode(p*decode(qc));if(!factor[k])factor[k]=pc;
        }
    }
    vector<vector<int>> table(2*qpow[5]);
    long long peels=0,replays=0;
    for(int g=1;g<=6;++g){
        long long tested=0,admissible=0,pairs=0;
        for(int bc=qpow[g];bc<2*qpow[g];++bc){
            if(bc%9==0)continue;
            ++tested;P B=decode(bc);vector<int> roots;
            int pc=factor[bc];
            if(!pc)roots=prime_roots(B);
            else{
                P p=decode(pc),Q=exact(B,p);
                const auto& xs=table[encode(Q)];const auto& ys=table[pc];
                if(xs.empty() || ys.empty())continue;
                P qm=mod(Q,p);
                if(qm.n>=0){
                    P qi=inverse(qm,p);
                    for(int xc:xs){
                        P a=decode(xc),am=mod(a,p);
                        for(int yc:ys){
                            P t=mod((decode(yc)-am)*qi,p);
                            roots.push_back(encode(a+Q*t));
                        }
                    }
                }else{
                    // Write d=a+Qt. Mod Qp the remaining condition is linear in t.
                    for(int xc:xs){
                        P a=decode(xc),v=mod(exact(numerator(a),Q),p);
                        P deriv=mod(x*(x6-scale(a,2)),p);
                        if(deriv.n>=0){
                            P t=mod(scale(v,2)*inverse(deriv,p),p);
                            roots.push_back(encode(a+Q*t));
                        }else{
                            ++singular_tests;
                            if(v.n<0)for(int tc=0;tc<qpow[p.n];++tc){
                                roots.push_back(encode(a+Q*decode(tc)));++singular_lifts;
                            }
                        }
                    }
                }
            }
            if(roots.empty())continue;
            sort(roots.begin(),roots.end());
            assert(adjacent_find(roots.begin(),roots.end())==roots.end());
            ++admissible;pairs+=roots.size();
            if(g<6)table[bc]=move(roots);
            else for(int dc:roots){
                P d=decode(dc);assert(d.n<6);
                P E=exact(numerator(d),B);array<int,26> word{};
                if(!peel(B,d,E,word))continue;
                ++peels;replay(word);++replays;
                if(peels==1){
                    printpoly("B ascending:",B);printpoly("d ascending:",d);
                    printpoly("E ascending:",E);
                    cout<<"word:";for(int h:word)cout<<" "<<h;cout<<endl;
                }
            }
        }
        cout<<"degree "<<g<<" tested "<<tested<<" admissible "<<admissible
            <<" roots "<<pairs<<" ramified primes "<<ramified[g]<<endl;
    }
    cout<<"singular lift tests "<<singular_tests<<" actual singular lifts "<<singular_lifts<<"\n";
    cout<<"peel depth counts:";for(int i=1;i<=26;++i)cout<<" "<<depths[i];cout<<"\n";
    cout<<"full peels "<<peels<<" verified replays "<<replays
        <<" incidence residuals per replay "<<26*21<<endl;
}
"""
cc = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if cc is None:
    print("NO C++ COMPILER")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "sieve")
        build = subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                               input=src, text=True, capture_output=True)
        if build.returncode:
            print(build.stderr)
        else:
            p = subprocess.Popen([exe], cwd=td, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            try:
                output, _ = p.communicate(timeout=275)
            except subprocess.TimeoutExpired:
                p.kill()
                output, _ = p.communicate()
                print("TIME LIMIT")
            print(output, end="")
            print("exit:", p.returncode)
```
