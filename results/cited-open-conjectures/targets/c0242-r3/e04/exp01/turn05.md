```python
import os, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
using namespace std;
struct P {int x,y;};
P add(P a,P b,int p){int x=a.x+b.x,y=a.y+b.y;return {x>=p?x-p:x,y>=p?y-p:y};}
P sub(P a,P b,int p){int x=a.x-b.x,y=a.y-b.y;return {x<0?x+p:x,y<0?y+p:y};}
int pw[20];
bool prime(int p){if(p<2)return false;for(int d=2;d*d<=p;d++)if(p%d==0)return false;return true;}
struct Eq {int p; vector<P> w;};
Eq equation(int n,int p,bool center){
    int h=n-(1+int(center))*p,j=1-n%2,b=1;
    vector<int> inv(h+2,1);
    for(int k=2;k<=h+1;k++) inv[k]=p-int(int64_t(p/k)*inv[p%k]%p);
    Eq e{p,{}};
    for(int u=0;u<=h;u++){
        int x=(h-2*u+p)%p;
        int a=b*(j?x:1)%p;if((u&1)&&a)a=p-a;
        e.w.push_back({a,int(int64_t(a)*x%p*x%p)});
        if(u<h)b=int64_t(b)*(h-u)%p*inv[u+1]%p;
    }
    if(center){e.w.resize((h+1)/2);reverse(e.w.begin(),e.w.end());}
    return e;
}
// Enumerate balanced trits, retaining both residues; codes are little-endian base 3.
vector<P> table(const Eq &e,int k,int g){
    vector<P> v(pw[g]);v[0]={0,0};int p=e.p;
    for(int i=0;i<g;i++)for(int l=0;l<pw[i];l++){
        P q=v[l],c=e.w[k+i];
        v[l]=sub(q,c,p);v[l+pw[i]]=q;v[l+2*pw[i]]=add(q,c,p);
    }
    return v;
}
struct Chunk {
    vector<P> lo,hi;int p;
    Chunk(const Eq &e,int k,int g):lo(table(e,k,g/2)),hi(table(e,k+g/2,g-g/2)),p(e.p){}
    P get(int i)const{return add(lo[i%lo.size()],hi[i/lo.size()],p);}
};
struct Stage {
    int a,b,p,mask;vector<int> head,link,keys;
    vector<Chunk> A,B;
    Stage(const vector<Eq>& es,int i,int end,int from,int left):a(left),b(int(es[i].w.size())-from-a),p(es[i].p){
        for(int j=i;j<end;j++){
            A.emplace_back(es[j],from,a); B.emplace_back(es[j],from+a,b);
        }
        int sz=1;while(sz<pw[a])sz*=2;mask=sz-1;
        head.assign(sz,-1);link.resize(pw[a]);keys.resize(pw[a]);
        int k=0;
        for(P h:A[0].hi)for(P l:A[0].lo){
            P v=add(h,l,p);int z=v.x*p+v.y;
            keys[k]=z;link[k]=head[z&mask];head[z&mask]=k++;
        }
    }
};
using Word=basic_string<unsigned char>; // entries are trit+1
struct Search {
    vector<unique_ptr<Stage>> s;
    vector<vector<P>> target;
    vector<int> ia,ib;
    vector<Word> out;
    void rec(int i,const Word& prefix){
        Stage &q=*s[i];
        int bidx=0;
        for(P h:q.B[0].hi){
            P need=sub(target[i][i],h,q.p);
            for(P l:q.B[0].lo){
                P v=sub(need,l,q.p);int z=v.x*q.p+v.y;
                for(int u=q.head[z&q.mask];u>=0;u=q.link[u])if(q.keys[u]==z){
                    ia[i]=u;ib[i]=bidx;
                    if(i+1==(int)s.size()){
                        Word w=prefix;
                        for(int j=0;j<=i;j++){
                            int x=ia[j],y=ib[j];
                            for(int k=0;k<s[j]->a;k++){w.push_back(x%3);x/=3;}
                            for(int k=0;k<s[j]->b;k++){w.push_back(y%3);y/=3;}
                        }
                        out.push_back(move(w));
                        if(out.size()>50000)throw runtime_error("group output cap; no exclusion");
                    } else {
                        for(int j=i+1;j<(int)s.size();j++){
                            int d=j-i,p=s[j]->p;
                            target[i+1][j]=sub(sub(target[i][j],q.A[d].get(u),p),q.B[d].get(bidx),p);
                        }
                        rec(i+1,prefix);
                    }
                }
                bidx++;
            }
        }
    }
};
vector<Word> sieve(vector<Word> states,const vector<Eq>& es,int n,bool center){
    for(int i=0;i<(int)es.size();){
        int l=states.at(0).size(),k=i,orig=l,mx=0;
        double est=states.size();
        Search z;
        do{
            int g=int(es[k].w.size())-l;
            int a=min({g,14,int(ceil((g+log(max(1.,est))/log(3.))/2))});
            mx=max(mx,g);
            z.ia.push_back(a);
            est=max(1.,est*(pow(3.,g)/(double(es[k].p)*es[k].p)));
            l+=g;k++;
        }while(k<(int)es.size()&&est>32);
        l=orig;
        for(int j=i;j<k;j++){
            z.s.emplace_back(new Stage(es,j,k,l,z.ia[j-i]));l=es[j].w.size();
        }
        z.ib.resize(k-i);
        z.target.assign(k-i,vector<P>(k-i));
        for(auto &w:states){
            for(int j=i;j<k;j++){
                P v{0,0};auto &e=es[j];
                for(int t=0;t<orig;t++)
                    if(w[t]==0)v=add(v,e.w[t],e.p);
                    else if(w[t]==2)v=sub(v,e.w[t],e.p);
                z.target[0][j-i]=v;
            }
            z.rec(0,w);
        }
        states=move(z.out);
        if(mx>=22)cout<<n<<(center?" center ":" ends ")<<es[i].p<<".."<<es[k-1].p<<" gap "<<mx<<" width "<<l<<" live "<<states.size()<<endl;
        i=k;
    }
    return states;
}
vector<Word> templates(int n,int l){
    vector<Word> v={Word(l,1),Word(l,0)};
    if(!(n&1)){Word w(l,0);for(int i=1;i<l;i+=2)w[i]=2;v.push_back(w);}
    sort(v.begin(),v.end());return v;
}
void run(int n){
    int last=6581;while(!prime(last))--last;
    vector<Eq> es;
    for(int p=8146;p>=last;p--)if(prime(p))es.push_back(equation(n,p,false));
    auto E=sieve(templates(n,n-8147+1),es,n,false);sort(E.begin(),E.end());
    int l=es.back().w.size();
    cout<<n<<" end final width "<<l<<" count "<<E.size()<<" templates only "<<(E==templates(n,l))<<endl;
    if(E!=templates(n,l))return;
    es.clear();
    for(int p=4078;p>=3299;p--)if(prime(p)){
        auto full=equation(n,p,true);
        // Verify zero endpoint RHS of both center congruences for all
        // surviving templates. Center antisymmetry then permits division by 2.
        int h=n-2*p;if(h>=l)throw runtime_error("insufficient end width");
        auto w=equation(h+p,p,false);
        // equation() selects j from its dimension; h+p has opposite parity
        // to n, so compute the endpoint RHS directly with the correct parity.
        int b=1;
        vector<int> inv(h+2,1);for(int t=2;t<=h+1;t++)inv[t]=p-int(int64_t(p/t)*inv[p%t]%p);
        vector<P> sums(E.size(),{0,0});
        for(int u=0;u<=h;u++){
            int x=(h-2*u+p)%p,a=b*((n&1)?1:x)%p;
            if((u&1)&&a)a=p-a;
            P c{a,int(int64_t(a)*x%p*x%p)};
            for(size_t t=0;t<E.size();t++){
                if(E[t][u]==2)sums[t]=add(sums[t],c,p);
                if(E[t][u]==0)sums[t]=sub(sums[t],c,p);
            }
            if(u<h)b=int64_t(b)*(h-u)%p*inv[u+1]%p;
        }
        for(P s:sums)if(s.x||s.y)throw runtime_error("nonzero end RHS");
        es.push_back(move(full));
    }
    int start=(n-2*4079+1)/2;
    auto S=sieve({Word(start,1)},es,n,true);
    int d=es.back().w.size();
    cout<<n<<" center final halfwidth "<<d<<" count "<<S.size()<<" zero only "<<(S==vector<Word>{Word(d,1)})<<endl;
}
int main(){pw[0]=1;for(int i=1;i<20;i++)pw[i]=pw[i-1]*3;
    for(int n:{8247,8252,8253})run(n);
}
'''
with tempfile.TemporaryDirectory() as d:
    f=Path(d)/'s.cpp'
    f.write_text(src)
    exe=Path(d)/'s'
    subprocess.run(['g++','-std=c++17','-O3',str(f),'-o',str(exe)],check=True)
    try:
        p=subprocess.run([str(exe)],timeout=280)
        print("return code", p.returncode)
    except subprocess.TimeoutExpired:
        print("Time limit; only printed final checkpoints are complete.")
```
