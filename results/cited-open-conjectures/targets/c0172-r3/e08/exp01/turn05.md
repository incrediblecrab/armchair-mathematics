```python
from pathlib import Path
import tempfile, subprocess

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
using B=unsigned; using U=uint64_t; using G=array<B,17>;
int lo(B x){return __builtin_ctz(x);}
int wt(B x){return __builtin_popcount(x);}
int low(U x){return __builtin_ctzll(x);}
void add(G&g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
string canon(const G&g,int n){
    int d[17],fr[17][17]={},op[17][17];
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
            int id[17]={},q[17],start[17],prev[17],end=1;
            q[0]=a;id[a]=1;start[a]=h;prev[a]=lo(c);
            string s;s.reserve(7*n);
            for(int j=0;j<end;j++){
                int u=q[j],v=start[u],p=prev[u];
                do{
                    if(!id[v]){
                        q[end++]=v;id[v]=end;start[v]=u;prev[v]=op[u][v]^p;
                    }
                    s.push_back(char(id[v]));int w=op[u][v]^p;p=v;v=w;
                }while(v!=start[u]);
                s.push_back(0);
            }
            if(out.empty()||s<out)out=move(s);
        }
    }
    return out;
}
vector<G> gen(){
    G g{};for(int i=0;i<4;i++){add(g,i,(i+1)%4);add(g,i,4);add(g,i,5);}
    vector<G> gs{g};
    for(int n=6;n<17;n++){
        unordered_set<string> seen;vector<G> next;
        for(const G&p:gs)for(int u=0;u<n;u++){
            int cyc[17],k=0,v=lo(p[u]),last=lo(p[u]&p[v]);
            do{cyc[k++]=v;int w=lo((p[u]&p[v])&~(1u<<last));last=v;v=w;}while(v!=cyc[0]);
            for(int i=0;i<k;i++)for(int j=i+2;j<k;j++){
                if(i==0 && j==k-1)continue;
                G h=p;
                for(int l=i+1;l<j;l++){del(h,u,cyc[l]);add(h,n,cyc[l]);}
                add(h,u,n);add(h,n,cyc[i]);add(h,n,cyc[j]);
                if(seen.insert(canon(h,n+1)).second)next.push_back(h);
            }
        }
        gs.swap(next);
    }
    return gs;
}

constexpr B V=(1u<<17)-1;
constexpr U E=(U(1)<<45)-1;
struct Sphere{
    U inc[17]={},ban[17]={},conf[45]={};
    B ends[45],f[30];
    Sphere(const G&g){
        int ids[17][17]={},ne=0,nf=0;
        for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)if(g[i]>>j&1){
            int e=ne++;U b=U(1)<<e;ids[i][j]=e;ends[e]=(1u<<i)|(1u<<j);
            inc[i]|=b;inc[j]|=b;
            for(B q=ends[e]|(g[i]&g[j]);q;q&=q-1)ban[lo(q)]|=b;
        }
        for(int i=0;i<17;i++)for(int j=i+1;j<17;j++)if(g[i]>>j&1)
            for(int k=j+1;k<17;k++)if((g[i]&g[j])>>k&1){
                f[nf++]=(1u<<i)|(1u<<j)|(1u<<k);
                U t=(U(1)<<ids[i][j])|(U(1)<<ids[i][k])|(U(1)<<ids[j][k]);
                for(U q=t;q;q&=q-1)conf[low(q)]|=t;
            }
        assert(ne==45&&nf==30);
    }
    bool cover(B need,U av){
        if(!need)return true;
        U ch=0;int best=99;
        for(B q=need;q;q&=q-1){
            U opts=inc[lo(q)]&av;int k=__builtin_popcountll(opts);
            if(!k)return false;
            if(k<best)best=k,ch=opts;
        }
        for(;ch;ch&=ch-1){
            int e=low(ch);
            if(cover(need&~ends[e],av&~conf[e]))return true;
        }
        return false;
    }
};

using Dom=array<B,4>;
struct Disk{
    B vertices,allfaces,fac[30],at[17]={},nb[17],ineq[17],req;
    int nf=0; Dom solution{};
    vector<B> done;
    Disk(const G&g,const Sphere&s,int p){
        vertices=V^(1u<<p);
        for(int i=0;i<17;i++)nb[i]=g[i]&vertices;
        for(B t:s.f)if(!(t>>p&1)){
            fac[nf]=t;
            for(B q=t;q;q&=q-1)at[lo(q)]|=1u<<nf;
            ++nf;
        }
        allfaces=(1u<<nf)-1;
    }
    void clique(B t){
        for(B q=t;q;q&=q-1)ineq[lo(q)]|=t^(q&-q);
    }
    bool solve_rec(Dom d,Dom sent){
        for(;;){
            if((d[0]|d[1]|d[2]|d[3])!=vertices)return false;
            bool change=false;
            for(int c=0;c<4;c++){
                B single=d[c]&~(d[c^1]|d[c^2]|d[c^3]),z=single&~sent[c];
                sent[c]|=z;
                B cuts=0;
                for(;z;z&=z-1)cuts|=ineq[lo(z)];
                if(cuts&d[c]){d[c]&=~cuts;change=true;}
            }
            if(change)continue;
            for(int c=0;c<4;c++)for(int h=c+1;h<4;h++){
                B poss=d[c]|d[h],must=0;
                for(B q=req;q;q&=q-1){
                    B z=nb[lo(q)]&poss;
                    if(!z)return false;
                    if(!(z&(z-1)))must|=z;
                }
                for(int j=0;j<4;j++)if(j!=c&&j!=h&&(must&d[j])){
                    d[j]&=~must;change=true;
                }
            }
            if(!change)break;
        }
        B free=vertices&~(sent[0]|sent[1]|sent[2]|sent[3]);
        if(!free){solution=d;return true;}
        int best=999,v=-1;
        for(B q=free;q;q&=q-1){
            int i=lo(q);B b=1u<<i;
            int k=!!(b&d[0])+!!(b&d[1])+!!(b&d[2])+!!(b&d[3]);
            int score=24*k-wt(ineq[i]&free);
            if(score<best)best=score,v=i;
        }
        B b=1u<<v;
        for(int c=0;c<4;c++)if(d[c]&b){
            Dom next=d;
            for(int j=0;j<4;j++)if(c!=j)next[j]&=~b;
            if(solve_rec(next,sent))return true;
        }
        return false;
    }
    bool solve(B mask,B demand){
        req=demand;fill(ineq,ineq+17,0u);
        B anchor=0;
        for(B q=mask;q;q&=q-1){anchor=fac[lo(q)];clique(anchor);}
        for(B q=demand;q;q&=q-1){
            int i=lo(q);
            if(wt(nb[i])==3){clique(nb[i]);if(!anchor)anchor=nb[i];}
        }
        if(!anchor)anchor=vertices&-vertices;
        Dom d={vertices,vertices,vertices,vertices};
        for(int c=0;anchor;c++,anchor&=anchor-1)
            for(int j=0;j<4;j++)if(j!=c)d[j]&=~(anchor&-anchor);
        if(!solve_rec(d,{}))return false;
        for(B q=vertices;q;q&=q-1){
            int i=lo(q),k=0;for(B cl:solution)k+=!!(cl&(1u<<i));assert(k==1);
        }
        for(B q=mask;q;q&=q-1){
            B t=fac[lo(q)];for(B cl:solution)assert(wt(cl&t)<=1);
        }
        assert(!(bad()&demand));
        return true;
    }
    B bad()const{
        B ans=0;
        for(B q=vertices;q;q&=q-1){
            int i=lo(q),k=0;for(B cl:solution)k+=!!(nb[i]&cl);
            if(k<min(wt(nb[i]),3))ans|=1u<<i;
        }
        return ans;
    }
    B failedmask=0;bool single=false;
    bool family(B mask){
        if(find(done.begin(),done.end(),mask)!=done.end())return true;
        if(solve(mask,vertices)){
            if(mask==allfaces)single=true;
        }else{
            B must=0;
            for(B q=vertices;q;q&=q-1)if(!(at[lo(q)]&mask))must|=q&-q;
            if(!solve(mask,must)){failedmask=mask;return false;}
            B deficient=bad();
            for(B q=deficient;q;q&=q-1){
                B child=mask&~at[lo(q)];assert(child!=mask);
                if(!family(child))return false;
            }
        }
        done.push_back(mask);return true;
    }
    string witness(){
        string w;
        for(int i=0;i<17;i++)if(vertices>>i&1){
            int c=0;while(!(solution[c]>>i&1))++c;
            w+=char('0'+c);
        }
        return w;
    }
};
int main(int argc,char**argv){
    auto start=chrono::steady_clock::now();
    auto gs=gen();assert(gs.size()==158428);
    int begin=argc>1?stoi(argv[1]):0,stop=begin;
    long long pass[17]={},single[17]={},masks=0,nodes=0,covered=0;
    int worst=0,wp=0;G wg{};
    for(int j=begin;j<(int)gs.size();j++){
        if((j%64)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>263)break;
        const G&g=gs[j];Sphere s(g);
        for(int p=0;p<17;p++){
            if(s.cover(V^(1u<<p),E&~s.ban[p])){++covered;continue;}
            Disk d(g,s,p);int b=wt(g[p]);
            if(!pass[b]){
                bool ok=d.solve(0,d.vertices);cout<<"first b="<<b<<" pole="<<p<<" rows";
                for(B z:g)cout<<" "<<z;
                cout<<" empty-mask unrestricted witness (skip pole) "<<(ok?d.witness():"NONE")<<endl;
            }
            if(!d.family(d.allfaces)){
                cout<<"UNRESOLVED core "<<j<<" pole "<<p<<" rows";
                for(B z:g)cout<<" "<<z;
                cout<<" selected triples (vertex bitmasks):";
                for(B q=d.failedmask;q;q&=q-1)cout<<" "<<d.fac[lo(q)];
                cout<<endl;return 0;
            }
            ++pass[b];single[b]+=d.single;masks+=1LL<<d.nf;nodes+=d.done.size();
            if((int)d.done.size()>worst)worst=d.done.size(),wg=g,wp=p;
        }
        stop=j+1;
    }
    cout<<"completed sphere interval ["<<begin<<","<<stop<<") of "<<gs.size()<<endl;
    cout<<"cover successes "<<covered<<"; no-cover exact passes by boundary (total, single all-mask witness):\n";
    for(int b=4;b<17;b++)if(pass[b])cout<<b<<" "<<pass[b]<<" "<<single[b]<<"\n";
    cout<<"no-cover zero-deficit base/mask pairs "<<masks<<" mask nodes "<<nodes<<" max nodes "<<worst<<"\n";
    cout<<"worst pole "<<wp<<" cone rows";for(B z:wg)cout<<" "<<z;cout<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    p = Path(name).resolve()
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", str(p/"s.cpp"), "-o", str(p/"s")], check=True)
    subprocess.run([str(p/"s"), "0"], check=True)
```
