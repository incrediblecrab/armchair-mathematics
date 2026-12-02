```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
#ifdef USE_GMP
#include <gmpxx.h>
using Z = mpz_class;
unsigned rem(const Z& a,unsigned q){return mpz_fdiv_ui(a.get_mpz_t(),q);}
#else
#include <boost/multiprecision/cpp_int.hpp>
using Z = boost::multiprecision::cpp_int;
unsigned rem(const Z& a,unsigned q){return (a%q).convert_to<unsigned>();}
#endif
using namespace std;
constexpr int G=51,W=3*G-3,MAXW=W+4;
using A=vector<int>;
struct Node{
    A a;
    int w,up=-1;
    array<int,3> down{},join{};
    vector<pair<int,int>> parts;
};
vector<Node> nodes;
unordered_map<int,int> ids;
int key(const A& a){
    int k=0;
    for(int d:a) k=k*256+d;
    return k;
}
void gen(A a,int w){
    nodes.push_back({a,w});
    if(a.size()==3) return;
    for(int d=a.empty()?3:a.back();w+d-1<=MAXW;++d){
        a.push_back(d); gen(a,w+d-1); a.pop_back();
    }
}
int id(A a){
    sort(a.begin(),a.end());
    auto it=ids.find(key(a));
    return it==ids.end()?-1:it->second;
}
A lower(A a,int j){
    if(--a[j]==2) a.erase(a.begin()+j);
    return a;
}
int main(){
    gen({},0);
    sort(nodes.begin(),nodes.end(),[](auto& l,auto& r){
        return tie(l.w,l.a)<tie(r.w,r.a);
    });
    for(int i=0;i<(int)nodes.size();++i) ids[key(nodes[i].a)]=i;
    for(auto& q:nodes){
        const A& a=q.a;
        for(int j=0;j<(int)a.size();++j) q.down[j]=id(lower(a,j));
        A b=a;
        int d=b.empty()?2:b.back();
        if(!b.empty()) b.pop_back();
        A p=b;
        p.push_back(d+1);
        q.up=id(p);
        for(int j=0;j<(int)b.size();++j) q.join[j]=id(lower(p,j));
        for(int mask=0;mask<(1<<(int)b.size());++mask){
            A l{d+1},r;
            for(int j=0;j<(int)b.size();++j)
                ((mask>>j)&1?l:r).push_back(b[j]);
            q.parts.emplace_back(id(l),id(r));
        }
    }
    vector<int> order(nodes.size());
    iota(order.begin(),order.end(),0);
    auto priority=[](int j){
        auto& q=nodes[j];
        return make_pair(q.w-(int)q.a.size(),q.a.empty()?2:q.a.back());
    };
    sort(order.begin(),order.end(),[&](int i,int j){return priority(i)>priority(j);});
    auto size_at=[](int g,int z){
        return upper_bound(nodes.begin(),nodes.end(),3*g-3+z,
                 [](int w,const Node& q){return w<q.w;})-nodes.begin();
    };

    vector<Z> T(G+1,1),H(G+1),one(G+1);
    vector<vector<Z>> S(G+1),C(W+1),two(G+1);
    Z one_den=1;
    for(int g=0;g<=G;++g){
        for(int p=2;p<=2*g+1;++p){
            bool prime=true;
            for(int j=2;j*j<=p;++j) if(p%j==0) prime=false;
            if(prime) for(int k=2*g/(p-1);k;k/=p)
                for(int j=0;j<k;++j) T[g]*=p;
        }
        if(g){
            one_den*=24*g;
            assert(T[g]%one_den==0 && T[g]%(12*T[g-1])==0);
            one[g]=T[g]/one_den;
            H[g]=T[g]/(12*T[g-1]);
        }
        for(int h=0;h<=g;++h){
            Z den=T[h]*T[g-h];
            assert(T[g]%den==0);
            S[g].push_back(T[g]/den);
        }
    }
    for(int n=0;n<=W;++n){
        C[n].resize(n+1,1);
        for(int j=1;j<n;++j) C[n][j]=C[n-1][j-1]+C[n-1][j];
    }
    vector<Z> four;
    for(int g=0;g<=G;++g){
        vector<Z> f(size_at(g,0));
        for(int i:order){
            if(i>=(int)f.size()) continue;
            const auto& q=nodes[i];
            int r=q.a.size(),m=3*g-3-q.w,n=m+r;
            if(n==0) continue;
            if(n==1){f[i]=one[g];continue;}
            int m0=m-(r==0);
            assert(q.up>=0 && q.up<(int)four.size());
            Z rhs=H[g]*four[q.up];
            for(auto [l,b]:q.parts){
                assert(l>=0 && b>=0);
                int wl=nodes[l].w;
                for(int j=(2-wl%3);j<=m0;j+=3){
                    int h=(wl+j+1)/3;
                    assert(h>0 && h<g && l<(int)two[h].size() && b<(int)two[g-h].size());
                    rhs+=C[m0][j]*S[g][h]*two[h][l]*two[g-h][b];
                }
            }
            int div=2*g+n-1;
            assert(rem(rhs,div)==0);
            rhs/=div;
            if(m0) rhs-=m0*(2*g+n-3)*f[q.up];
            for(int j=0;j<r-1;++j) rhs-=f[q.join[j]];
            assert(rhs>0);
            f[i]=std::move(rhs);
        }
        if(g==2){
            assert(f[id({})]*240==7*T[g]);
            assert(f[id({3})]*5760==29*T[g]);
        }
        if(g==G){
            unsigned unit_inv=1;
            Z unit=T[G];
            int t=0;
            while(rem(unit,5)==0){unit/=5;++t;}
            assert(t==31);
            while(rem(unit,125)*unit_inv%125!=1) ++unit_inv;
            int counts[4]={},passes[4]={},shown=0;
            map<int,int> hist[4];
            for(int i=0;i<(int)f.size();++i){
                auto& q=nodes[i];
                int r=q.a.size(),m=W-q.w;
                unsigned v=rem(f[i],1953125); // 5^9
                ++counts[r];
                if(v%15625==0) ++passes[r];
                int e=0;
                for(unsigned x=v;e<9 && x%5==0;x/=5) ++e;
                ++hist[r][31-e]; // bin 22 means <=22
                if((e<6 && shown++<8) || (r==1 && q.a[0]==125)){
                    cout<<"m="<<m<<" A=";
                    for(int d:q.a) cout<<d<<",";
                    cout<<" T*I mod 5^9="<<v<<" valuation(I)="<<e-31;
                    if(e==6) cout<<" 5^25 I mod 125="<<(v/15625*unit_inv)%125;
                    cout<<"\n";
                }
                if(r==1 && q.a[0]==125)
                    assert(e==6 && (v/15625*unit_inv)%125==93);
            }
            for(int r=0;r<=3;++r){
                cout<<"r="<<r<<" count="<<counts[r]<<" zero_mod_15625="<<passes[r]<<" histogram:";
                for(auto [e,c]:hist[r]) cout<<" "<<e<<":"<<c;
                cout<<"\n";
            }
            break;
        }
        for(int z=1;z<=4;++z){
            vector<Z> next(size_at(g,z));
            for(int i=0;i<(int)next.size();++i){
                auto& q=nodes[i];
                int r=q.a.size(),m=3*g-3+z-q.w,n=z+m+r;
                if(g==0){
                    assert(r==0 && ((z==3 && m==0)||(z==4 && m==1)));
                    next[i]=1;
                }else if(g==1 && z==1 && m==1 && r==0){
                    next[i]=T[1]/24;
                }else{
                    if(m) next[i]=m*(2*g+n-4)*f[i];
                    for(int j=0;j<r;++j) next[i]+=f[q.down[j]];
                }
            }
            if(z==2) two[g]=next;
            f=std::move(next);
        }
        four=std::move(f);
        if(g%10==0) cerr<<"finished genus "<<g<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory(dir=".") as tmp:
    path = Path(tmp).resolve()
    (path/"kdv.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    for flags in (["-DUSE_GMP", "-lgmpxx", "-lgmp"], []):
        p = subprocess.run([cc, "-O3", "-std=c++17", str(path/"kdv.cpp"), "-o",
                            str(path/"kdv"), *flags], capture_output=True, text=True)
        if p.returncode == 0:
            print("integer backend:", "GMP" if flags else "Boost", flush=True)
            break
    else:
        raise RuntimeError(p.stderr)
    subprocess.run([str(path/"kdv")], check=True, timeout=278)
```
