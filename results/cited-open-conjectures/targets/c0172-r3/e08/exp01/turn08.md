```python
from pathlib import Path
import tempfile, subprocess

# The order-16 seam test discharges chorded order-17 roots: every piece
# is smaller. A nonempty triangular filling also leaves a smaller root.
# Test the remaining bare chordless roots, and distinguish minimum-size
# flip covers from arbitrary covers on the odd-order marked spheres.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using B=unsigned;using U=uint64_t;using G=array<B,18>;using D=array<B,4>;
int lo(B x){return __builtin_ctz(x);} int wt(B x){return __builtin_popcount(x);}
int lu(U x){return __builtin_ctzll(x);} int wc(U x){return __builtin_popcountll(x);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string canon(const G&g,int n){
    int d[18],fr[18][18]={},op[18][18];
    for(int u=0;u<n;u++)d[u]=wt(g[u]);
    for(int u=0;u<n;u++)for(B q=g[u];q;q&=q-1){
        int v=lo(q);B z=g[u]&g[v];assert(wt(z)==2);
        op[u][v]=lo(z)^lo(z&(z-1));++fr[d[u]][d[v]];
    }
    int best=9999,du=0,dv=0;
    for(int i=4;i<n;i++)for(int j=4;j<n;j++)
        if(fr[i][j]&&fr[i][j]<best)best=fr[i][j],du=i,dv=j;
    string out;
    for(int a=0;a<n;a++)if(d[a]==du)for(B b=g[a];b;b&=b-1){
        int h=lo(b);if(d[h]!=dv)continue;
        for(B c=g[a]&g[h];c;c&=c-1){
            int id[18]={},q[18],st[18],pr[18],end=1;
            q[0]=a;id[a]=1;st[a]=h;pr[a]=lo(c);string s;s.reserve(7*n);
            for(int j=0;j<end;j++){
                int u=q[j],v=st[u],p=pr[u];
                do{
                    if(!id[v]){
                        q[end++]=v;id[v]=end;st[v]=u;pr[v]=op[u][v]^p;
                    }
                    s.push_back(char(id[v]));int w=op[u][v]^p;p=v;v=w;
                }while(v!=st[u]);s.push_back(0);
            }
            if(out.empty()||s<out)out=move(s);
        }
    }
    return out;
}
bool contractible(const G&g,int u,int v){
    B common=g[u]&g[v];
    for(B q=common;q;q&=q-1)if(wt(g[lo(q)])==4)return false;
    B a=g[u]&~(common|(1u<<v)),b=g[v]&~(common|(1u<<u));
    for(;a;a&=a-1)if(g[lo(a)]&b)return false;
    return true;
}
bool preferred(const G&g,int n,int s,int t){
    // Retain every tie for the minimum contractible-edge degree pair.
    // Contracting such an edge recovers a parent in the preceding layer.
    int d[18];for(int i=0;i<n;i++)d[i]=wt(g[i]);
    int m=min(d[s],d[t]),M=max(d[s],d[t]);
    for(int i=0;i<n;i++)if(d[i]<=m)for(B q=g[i];q;q&=q-1){
        int j=lo(q);
        if(d[j]>=d[i] && (d[i]<m || d[j]<M) && contractible(g,i,j))return false;
    }
    return true;
}
vector<G> expand(const vector<G>&gs,int n){
    unordered_set<string> seen;vector<G> next;
    for(const G&p:gs)for(int u=0;u<n;u++){
        int cyc[18],k=0,v=lo(p[u]),last=lo(p[u]&p[v]);
        do{cyc[k++]=v;int w=lo((p[u]&p[v])&~(1u<<last));last=v;v=w;}while(v!=cyc[0]);
        for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
            if(!i&&j==k-1)continue;
            G h=p;
            for(int l=i+1;l<j;l++){del(h,u,cyc[l]);add(h,n,cyc[l]);}
            add(h,u,n);add(h,n,cyc[i]);add(h,n,cyc[j]);
            if(preferred(h,n+1,u,n)&&seen.insert(canon(h,n+1)).second)next.push_back(h);
        }
    }
    return next;
}
struct Sphere{
    B V,ends[48],tv[32];U inc[18]={},ban[18]={},conf[48]={},fe[32],E;
    int nf=0;
    Sphere(const G&g,int n){
        V=(1u<<n)-1;
        int id[18][18]={},ne=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1){
            int e=ne++;U b=U(1)<<e;id[i][j]=e;ends[e]=(1u<<i)|(1u<<j);
            inc[i]|=b;inc[j]|=b;
            for(B q=ends[e]|(g[i]&g[j]);q;q&=q-1)ban[lo(q)]|=b;
        }
        E=(U(1)<<ne)-1;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)
            for(int k=j+1;k<n;k++)if((g[i]&g[j])>>k&1){
                U x=fe[nf]=(U(1)<<id[i][j])|(U(1)<<id[i][k])|(U(1)<<id[j][k]);
                tv[nf++]=(1u<<i)|(1u<<j)|(1u<<k);
                for(U q=x;q;q&=q-1)conf[lu(q)]|=x;
            }
        assert(ne==3*n-6&&nf==2*n-4);
    }
    bool search(B need,U av,int budget,U&res){
        if(!need){res=0;return true;}
        if(wt(need)>2*budget)return false;
        U ch=0;int best=99;
        for(B q=need;q;q&=q-1){
            U opts=inc[lo(q)]&av;int k=wc(opts);
            if(!k)return false;
            if(k<best)best=k,ch=opts;
        }
        for(;ch;ch&=ch-1){
            int e=lu(ch);
            if(search(need&~ends[e],av&~conf[e],budget-1,res)){
                res|=U(1)<<e;return true;
            }
        }
        return false;
    }
    bool cover(B need,U forbidden,int budget){
        U res;if(!search(need,E&~forbidden,budget,res))return false;
        assert(!(res&forbidden)&&wc(res)<=budget);
        for(B q=need;q;q&=q-1)assert(res&inc[lo(q)]);
        for(int i=0;i<nf;i++)assert(wc(res&fe[i])<=1);
        return true;
    }
};
struct Disk{
    B V,full,fac[32],at[18]={},nb[18],ineq[18],req,failed=0;
    int nf=0;D sol{};vector<B> done;
    Disk(const G&g,const Sphere&s,int p){
        V=s.V^(1u<<p);
        for(int i=0;i<18;i++)nb[i]=g[i]&V;
        for(int i=0;i<s.nf;i++)if(!(s.tv[i]>>p&1)){
            B t=fac[nf]=s.tv[i];
            for(B q=t;q;q&=q-1)at[lo(q)]|=1u<<nf;
            ++nf;
        }
        full=(1u<<nf)-1;
    }
    void clique(B t){for(B q=t;q;q&=q-1)ineq[lo(q)]|=t^(q&-q);}
    bool rec(D d,D sent){
        for(;;){
            if((d[0]|d[1]|d[2]|d[3])!=V)return false;
            bool change=false;
            for(int c=0;c<4;c++){
                B z=d[c]&~(d[c^1]|d[c^2]|d[c^3]|sent[c]),cuts=0;sent[c]|=z;
                for(;z;z&=z-1)cuts|=ineq[lo(z)];
                if(cuts&d[c]){d[c]&=~cuts;change=true;}
            }
            if(change)continue;
            for(int c=0;c<4;c++)for(int h=c+1;h<4;h++){
                B poss=d[c]|d[h],must=0;
                for(B q=req;q;q&=q-1){
                    B z=nb[lo(q)]&poss;if(!z)return false;
                    if(!(z&(z-1)))must|=z;
                }
                for(int j=0;j<4;j++)if(j!=c&&j!=h&&(must&d[j])){d[j]&=~must;change=true;}
            }
            if(!change)break;
        }
        B free=V&~(sent[0]|sent[1]|sent[2]|sent[3]);
        if(!free){sol=d;return true;}
        int best=999,v=-1;
        for(B q=free;q;q&=q-1){
            int i=lo(q);B b=1u<<i;
            int k=!!(b&d[0])+!!(b&d[1])+!!(b&d[2])+!!(b&d[3]);
            int score=24*k-wt(ineq[i]&free);if(score<best)best=score,v=i;
        }
        B b=1u<<v;
        for(int c=0;c<4;c++)if(d[c]&b){
            D next=d;for(int j=0;j<4;j++)if(c!=j)next[j]&=~b;
            if(rec(next,sent))return true;
        }
        return false;
    }
    B bad()const{
        B ans=0;
        for(B q=V;q;q&=q-1){
            int i=lo(q),k=0;for(B cl:sol)k+=!!(nb[i]&cl);
            if(k<min(wt(nb[i]),3))ans|=1u<<i;
        }
        return ans;
    }
    bool solve(B mask,B demand){
        req=demand;fill(ineq,ineq+18,0u);B anchor=0;
        for(B q=mask;q;q&=q-1){anchor=fac[lo(q)];clique(anchor);}
        for(B q=demand;q;q&=q-1){
            int i=lo(q);assert(wt(nb[i])>=3);
            if(wt(nb[i])==3){clique(nb[i]);if(!anchor)anchor=nb[i];}
        }
        if(!anchor)anchor=V&-V;
        D d={V,V,V,V};
        for(int c=0;anchor;c++,anchor&=anchor-1)
            for(int j=0;j<4;j++)if(j!=c)d[j]&=~(anchor&-anchor);
        if(!rec(d,{}))return false;
        for(B q=V;q;q&=q-1){
            int k=0;for(B cl:sol)k+=!!(cl&(q&-q));assert(k==1);
        }
        for(B q=mask;q;q&=q-1)for(B cl:sol)assert(wt(cl&fac[lo(q)])<=1);
        assert(!(bad()&demand));return true;
    }
    bool family(B mask){
        if(find(done.begin(),done.end(),mask)!=done.end())return true;
        if(!solve(mask,V)){
            B must=0;
            for(B q=V;q;q&=q-1)if(!(at[lo(q)]&mask))must|=q&-q;
            if(!solve(mask,must)){failed=mask;return false;}
            B def=bad();
            for(B q=def;q;q&=q-1)if(!family(mask&~at[lo(q)]))return false;
        }
        done.push_back(mask);return true;
    }
};
int main(){
    auto t0=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    G g{};for(int i=0;i<4;i++){add(g,i,(i+1)%4);add(g,i,4);add(g,i,5);}
    vector<G> gs{g};
    for(int n=6;n<17;n++)gs=expand(gs,n);
    assert(gs.size()==158428);
    long long sizes[3]={};
    for(const G&h:gs){
        Sphere s(h,17);
        for(int i=0;i<s.nf;i++){
            int r=s.cover(s.V,s.fe[i],9)?0:(s.cover(s.V,s.fe[i],17)?1:2);
            if(r==2&&!sizes[2]){
                cout<<"marked failure face "<<s.tv[i]<<" rows";for(int j=0;j<17;j++)cout<<" "<<h[j];cout<<endl;
            }
            ++sizes[r];
        }
    }
    cout<<"17 sphere markings: minimum 9 flips / larger only / impossible: "<<sizes[0]<<" "<<sizes[1]<<" "<<sizes[2]<<" seconds "<<sec()<<endl;
    gs=expand(gs,17);cout<<"order-18 spheres "<<gs.size()<<" seconds "<<sec()<<endl;
    long long cover=0,bare=0,cpairs=0,residual=0;
    vector<B> holes(gs.size());int stop=0;
    for(const G&h:gs){
        Sphere s(h,18);
        for(int p=0;p<18;p++){
            B v=s.V^(1u<<p);long long k=1LL<<(32-wt(h[p]));
            if(s.cover(v,s.ban[p],17)){++cover;cpairs+=k;}
            else{
                Disk d(h,s,p);
                if(!d.solve(0,v)){
                    cout<<"UNRESTRICTED ZERO INFEASIBLE pole "<<p<<" rows";for(B z:h)cout<<" "<<z;cout<<endl;return 0;
                }
                ++bare;holes[stop]|=1u<<p;residual+=k;
            }
        }
        ++stop;
        if(!(stop%256)&&sec()>262)break;
    }
    cout<<"order-17 base disk sphere prefix "<<stop<<"/"<<gs.size()<<" flip cover "<<cover<<" no cover but D*=0 "<<bare<<" cover-certified masks "<<cpairs<<" residual masks "<<residual<<" seconds "<<sec()<<endl;
    if(stop!=(int)gs.size())return 0;
    int j=0;long long passes=0,single=0,masks=0,nodes=0;
    for(;j<stop&&sec()<262;j++){
        if(!holes[j])continue;
        auto&h=gs[j];Sphere s(h,18);
        for(B q=holes[j];q;q&=q-1){
            int p=lo(q);Disk d(h,s,p);
            if(!d.family(d.full)){
                cout<<"MASK ZERO INFEASIBLE pole "<<p<<" rows";for(B z:h)cout<<" "<<z;
                cout<<" inserted face vertex masks";for(B f=d.failed;f;f&=f-1)cout<<" "<<d.fac[lo(f)];
                cout<<endl;return 0;
            }
            ++passes;single+=d.done.size()==1;masks+=1LL<<d.nf;nodes+=d.done.size();
        }
    }
    cout<<"no-cover mask fallback sphere prefix "<<j<<"/"<<stop<<" passed "<<passes<<" single "<<single<<" zero-deficit pairs "<<masks<<" mask nodes "<<nodes<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    p=Path(name).resolve()
    (p/"next.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"next.cpp"),"-o",str(p/"next")],check=True)
    subprocess.run([str(p/"next")],check=True)
```
