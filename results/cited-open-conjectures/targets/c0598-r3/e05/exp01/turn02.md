```python
import subprocess, tempfile
from pathlib import Path

# Branch on the maximum degree d of G. Generate the resistant exterior
# component R itself, not G with an assumed connected exterior. Start at
# every possible hole: a chordal component is already one-cop-win.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using M=uint32_t;
using A=vector<M>;
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
M bit(int i){return M(1)<<i;}
#define EACH(i,S) for(M _q##i=(S);_q##i;_q##i&=_q##i-1) for(int i=ix(_q##i),_o##i=1;_o##i;_o##i=0)
auto started=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}
A extend(A a,M s){
    int n=a.size();
    EACH(i,s) a[i]|=bit(n);
    a.push_back(s);return a;
}
bool path(const A&a,int u,M forbid,int left){
    if(!left)return true;
    M q=a[u]&~forbid;
    if(left==1)return q!=0;
    EACH(i,q) if(path(a,i,forbid|a[u]|bit(u),left-1))return true;
    return false;
}
bool newbad(const A&a){
    // By reversal the added vertex is first, second, or third in a P6.
    int n=a.size()-1;
    if(path(a,n,bit(n),5))return true;
    EACH(b,a[n]){
        if(path(a,n,bit(b)|a[b],4))return true;
        EACH(c,a[b]&~(a[n]|bit(n)))
            if(path(a,n,bit(c)|a[c]|a[b]|bit(b),3))return true;
    }
    return false;
}
bool saturated_fold(const A&a,int d){
    for(int i=0;i<int(a.size());i++)if(pc(a[i])==d)
        for(int j=0;j<int(a.size());j++)if(i!=j && !(a[i]&~(a[j]|bit(j))))
            return true;
    return false;
}
using Cells=vector<vector<int>>;
string canon(const A&a,Cells p){
    int n=a.size();
    for(;;){
        int col[24]={};
        for(int j=0;j<int(p.size());j++)for(int i:p[j]) col[i]=j+1;
        Cells r;
        for(auto& c:p){
            if(c.size()==1){r.push_back(c);continue;}
            map<uint64_t,vector<int>> bins;
            for(int i:c){
                int t[12],k=0;
                EACH(j,a[i])t[k++]=col[j];
                sort(t,t+k);
                uint64_t h=1;
                for(int l=0;l<k;l++)h=(h<<5)|t[l];
                bins[h].push_back(i);
            }
            for(auto& x:bins)r.push_back(x.second);
        }
        if(r.size()==p.size())break;
        p=move(r);
    }
    int at=-1;
    for(int i=0;i<int(p.size());i++)if(p[i].size()>1 &&
        (at<0 || p[i].size()<p[at].size()))at=i;
    if(at<0){
        string out;
        for(int i=0;i<n;i++){
            M s=0;
            for(int j=0;j<n;j++)if(a[p[i][0]]&bit(p[j][0]))s|=bit(j);
            for(int j=0;j<3;j++)out.push_back(char((s>>(j*8))&255));
        }
        return out;
    }
    string best;
    M tried=0;
    for(int t:p[at]){
        bool twin=false;
        EACH(i,tried)if(!((a[t]^a[i])&~(bit(t)|bit(i))))twin=true;
        if(twin)continue;
        tried|=bit(t);
        Cells r=p;
        auto& c=r[at];
        c.erase(find(c.begin(),c.end(),t));
        r.insert(r.begin()+at,{t});
        string s=canon(a,move(r));
        if(best.empty()||s<best)best=move(s);
    }
    return best;
}
string key(const A&a){
    vector<int> all(a.size());iota(all.begin(),all.end(),0);
    return canon(a,{all});
}
A decode(const string&s){
    A a(s.size()/3);
    for(int i=0;i<int(a.size());i++)for(int j=0;j<3;j++)
        a[i]|=M((unsigned char)s[3*i+j])<<(8*j);
    return a;
}
bool resist(const A&a,int m){
    // Robber in vertices [0,m); both cops have all of a available.
    int n=a.size();M full=bit(m)-1;
    A nb=a;
    M t[24][24],r[24][24],u[24][24];
    for(int i=0;i<n;i++)nb[i]|=bit(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(t[i][j]=full&~(nb[i]|nb[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            M s=t[i][j],h=s;
            EACH(b,s)h|=a[b];
            r[i][j]=h&full;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            M h=full;EACH(b,nb[i])h&=r[b][j];u[i][j]=h;
        }
        bool change=false;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            M h=t[i][j];EACH(b,nb[j])h&=u[i][b];
            if(!h)return false; // Cops can walk to this placement, ignoring robber.
            if(h!=t[i][j])change=true;
            t[i][j]=h;
        }
        if(!change)return true;
    }
}
template<class F> void subsets(M avail,int k,M s,F& f){
    if(s)f(s);
    if(k>0)while(avail){
        M b=avail&-avail;avail^=b;subsets(avail,k-1,s|b,f);
    }
}
A cycle(int h){
    A a(h);
    for(int i=0;i<h;i++)a[i]=bit((i+1)%h)|bit((i+h-1)%h);
    return a;
}
int main(){
    cout.setf(ios::unitbuf);
    for(int d:{2,3,4}){
        set<string> level;
        int limit=21-d;
        for(int m=4;m<=limit;m++){
            if(m<=6)level.insert(key(cycle(m)));
            long long tough=0,access=0,live=0,visited=0;
            set<string> next;
            for(const auto& code:level){
                if((visited++%32)==0 && sec()>235){
                    cout<<"PARTIAL d="<<d<<" m="<<m<<" finished="<<visited-1
                        <<"/"<<level.size()<<" pending larger orders/degrees; no exclusion for this level\n";
                    return 0;
                }
                A a=decode(code);M avail=0;
                for(int i=0;i<m;i++)if(pc(a[i])<d)avail|=bit(i);
                if(resist(a,m)){
                    tough++;
                    vector<M> masks;
                    auto inspect=[&](M s){
                        A b=extend(a,s);
                        if(newbad(b)||path(b,m,bit(m),4))return;
                        if(resist(b,m))masks.push_back(s);
                    };
                    subsets(avail,d-1,0,inspect);
                    if(!masks.empty()){
                        access++;
                        bool ok=true;
                        for(int i=0;i<m;i++)for(int j=0;j<m;j++)
                            if(i!=j && !(a[i]&~(a[j]|bit(j)))){
                                bool found=false;
                                for(M s:masks)if((s&bit(i))&&!(s&bit(j)))found=true;
                                if(!found)ok=false;
                            }
                        if(ok){
                            live++;
                            cout<<"LIVE d="<<d<<" m="<<m<<" rows";
                            for(M s:a)cout<<" "<<s;
                            cout<<" access";for(M s:masks)cout<<" "<<s;
                            cout<<"\n";
                        }
                    }
                }
                if(m<limit){
                    auto grow=[&](M s){
                        A b=extend(a,s);
                        if(!saturated_fold(b,d)&&!newbad(b))next.insert(key(b));
                    };
                    subsets(avail,d,0,grow);
                }
            }
            cout<<"DONE d="<<d<<" m="<<m<<" presentations="<<level.size()
                <<" resistant="<<tough<<" with_access="<<access
                <<" internal_witness_compatible="<<live<<"\n";
            if(m>=6&&next.empty()){
                cout<<"END d="<<d<<" no pending levels through "<<limit<<"\n";
                break;
            }
            level=move(next);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td) / "residual")
    subprocess.run(["g++", "-x", "c++", "-std=c++17", "-O3", "-o", exe, "-"],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True, timeout=250)
```
