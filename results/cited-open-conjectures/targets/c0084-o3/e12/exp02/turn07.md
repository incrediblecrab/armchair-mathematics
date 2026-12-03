```python
from functools import cache
from pathlib import Path
import subprocess, tempfile

E=(1,1,1)
A=((2,0,-1),(0,2,-3),(-1,-1,2))
def step(C,v,i):
    a,b,c=C[i]; k=v[i]
    return v[0]-k*a,v[1]-k*b,v[2]-k*c
def prod(C,r):
    v=E
    for i in r: v=step(C,v,i)
    return v
def lifts(C,s):
    @cache
    def rec(v):
        if v==E: return {E:''}
        out={}
        for i,k in enumerate(v):
            if k<0:
                for p,r in rec(step(A,v,i)).items():
                    assert p[i]>0
                    out.setdefault(step(C,p,i),r+str(i))
        return out
    out=rec(prod(A,map(int,s))); rec.cache_clear()
    return out

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int64_t,3>; using U=uint64_t; using I=uint32_t;
const P E{1,1,1}, A[3]={{2,0,-1},{0,2,-3},{-1,-1,2}};
P C[3]; string H; int s[46];
P step(P v,int i,const P* B=C){
    auto k=v[i]; return {v[0]-k*B[i][0],v[1]-k*B[i][1],v[2]-k*B[i][2]};
}
struct Hash{
    size_t operator()(const P& v)const{
        U h=U(v[0])*0x9e3779b97f4a7c15ULL+U(v[1])*0xd6e8feb86659fd93ULL+
            U(v[2])*0x632be59bd9b4e019ULL;
        h^=h>>30; h*=0xbf58476d1ce4e5b9ULL; h^=h>>27;
        h*=0x94d049bb133111ebULL; return h^(h>>31);
    }
};
struct Node{P v; U r;};
struct Table{
    vector<Node> a;
    vector<I> t=vector<I>(4);
    void index(size_t n){
        t.assign(n,0);
        for(I k=0;k<a.size();k++){
            size_t p=Hash{}(a[k].v)&(n-1);
            while(t[p]) p=(p+1)&(n-1);
            t[p]=k+1;
        }
    }
    I get(const P& v)const{
        size_t m=t.size()-1,p=Hash{}(v)&m;
        while(I k=t[p]){
            if(a[k-1].v==v) return k-1;
            p=(p+1)&m;
        }
        return UINT32_MAX;
    }
    void add(P v,U w){
        if((a.size()+1)*10>t.size()*7) index(t.size()*2);
        size_t m=t.size()-1,p=Hash{}(v)&m;
        while(I k=t[p]){
            if(a[k-1].v==v) return;
            p=(p+1)&m;
        }
        t[p]=a.size()+1; a.push_back({v,w});
    }
};
string txt(U w){
    string r; for(int j=0;j<46;j++) if(w>>j&1) r+=H[j]; return r;
}
P prod(U w,const P* B=C){
    P v=E;
    while(w){
        int j=__builtin_ctzll(w); w&=w-1; v=step(v,s[j],B);
    }
    return v;
}
P affine(string r){P v=E; for(char c:r) v=step(v,c-'0',A); return v;}
bool le(P v,U w){
    while(w){
        int j=63-__builtin_clzll(w); w^=U(1)<<j;
        if(v[s[j]]<0) v=step(v,s[j]);
    }
    return v==E;
}
const P od[2]={affine("121202120121201212012120212012120212012"),
               affine("212012120121201212021201212021201210212")};
bool scan(int floor,const unordered_set<P,Hash>& xs){
    Table a; a.add(E,0);
    for(int j=0;j<46;j++){
        I n=a.a.size(); int i=s[j]; U bit=U(1)<<j;
        if(!floor){
            for(I k=0;k<n;k++){
                auto p=a.a[k];
                if(p.v[i]>0) a.add(step(p.v,i),p.r|bit);
            }
            if(a.a.size()>4100000){
                cout<<"full interval exceeded sizing limit at prefix "<<j+1
                    <<"; using exact upper window instead"<<endl;
                return false;
            }
        }else{
            Table b;
            for(auto& p:a.a){
                if(__builtin_popcountll(p.r)+(45-j)>=floor) b.add(p.v,p.r);
                if(p.v[i]>0) b.add(step(p.v,i),p.r|bit);
            }
            a=move(b);
        }
    }
    sort(a.a.begin(),a.a.end(),[](auto& p,auto& q){
        int d=__builtin_popcountll(p.r)-__builtin_popcountll(q.r);
        return d?d>0:p.r<q.r;
    });
    a.index(a.t.size());
    I N=a.a.size();
    vector<uint8_t> d(N),lift(N),original(N);
    vector<I> off(N+1),edges;
    U sumlen=0; I nt=0;
    for(I y=0;y<N;y++){
        auto &p=a.a[y]; int l=__builtin_popcountll(p.r);
        d[y]=46-l; nt+=(d[y]<=2); sumlen+=l;
        lift[y]=(l==36 && xs.count(p.v));
        if(l>=39 && l%2){
            P v=prod(p.r,A); original[y]=v==od[0]||v==od[1];
        }
    }
    assert(d[0]==0&&d[1]==1);
    cout<<"floor "<<floor<<" vertices "<<N<<" comparable seed lifts "
        <<count(lift.begin(),lift.end(),1)<<" tops/cuts "<<nt<<endl;
    edges.reserve(floor?N*10ULL:sumlen);
    for(I y=0;y<N;y++){
        auto [v,r]=a.a[y]; off[y]=edges.size();
        if(46-d[y]==floor) continue;
        P p=E; U m=r; int64_t ks[46];
        while(m){
            int j=__builtin_ctzll(m); m&=m-1;
            ks[j]=p[s[j]]; assert(ks[j]>0); p=step(p,s[j]);
        }
        assert(p==v);
        P B[3]={C[0],C[1],C[2]}; m=r;
        while(m){
            int j=63-__builtin_clzll(m),i=s[j]; m^=U(1)<<j;
            P b=B[i],u=v;
            for(int t=0;t<3;t++) u[t]+=ks[j]*b[t];
            if(y%8191==0) assert(u==prod(r^(U(1)<<j)));
            I z=a.get(u);
            if(z!=UINT32_MAX){
                assert(d[z]>d[y] && (d[z]-d[y])%2); edges.push_back(z);
            }else assert(floor);
            for(int k=0;k<3;k++) for(int t=0;t<3;t++) B[k][t]-=C[k][i]*b[t];
        }
    }
    off[N]=edges.size(); assert(edges.size()<UINT32_MAX);
    if(!floor) assert(edges.size()==sumlen);
    a.t.clear(); a.t.shrink_to_fit();
    vector<I> up(N); vector<uint8_t> above(N),det(N),origdet(N),parentPositive(N);
    using K=array<int,3>;
    map<K,U> counts;
    array<U,3> tops{},repaired{},repairPosAbove{},neither{};
    for(I w=0;w<nt;w++){
        int wd=d[w]; tops[wd]++;
        fill(up.begin(),up.end(),0); fill(above.begin(),above.end(),0);
        fill(det.begin(),det.end(),0); fill(origdet.begin(),origdet.end(),0);
        for(I y=w;y<N;y++){
            if(y!=w && !up[y]) continue;
            int q=int(up[y])+wd-d[y]; assert(q>=0);
            if(!w) parentPositive[y]=q>0;
            assert(!det[y]||above[y]);
            int label=q?-1:!above[y]?0:det[y]?det[y]:-2;
            counts[{wd,0,label}]++;
            if(lift[y]){
                counts[{wd,1,label}]++;
                if(!q && parentPositive[y]){
                    if(!repaired[wd])
                        cout<<"repaired seed example: parent,w,x "<<H<<" "<<txt(a.a[w].r)
                            <<" "<<txt(a.a[y].r)<<" positivity above "<<int(above[y])<<endl;
                    repaired[wd]++; repairPosAbove[wd]+=above[y];
                }
                if(!q&&above[y]&&!origdet[y]) neither[wd]++;
            }
            if(label==-2){
                cout<<"HIT J empty: w,x "<<txt(a.a[w].r)<<" "<<txt(a.a[y].r)
                    <<" base degree "<<46-wd<<endl;
                bool found=false;
                for(I z=w;z<y;z++) if(z==w||up[z]){
                    int dz=46-d[z]+int(up[z]);
                    if(find(edges.begin()+off[z],edges.begin()+off[z+1],y)!=edges.begin()+off[z+1])
                        cout<<"neighbor "<<txt(a.a[z].r)<<" degree "<<dz<<endl;
                    if(!found && dz>46-wd && le(a.a[y].v,a.a[z].r)){
                        cout<<"positive z "<<txt(a.a[z].r)<<" degree "<<dz<<endl; found=true;
                    }
                }
                assert(found); exit(0);
            }
            for(I e=off[y];e<off[y+1];e++){
                I z=edges[e]; int rise=d[z]-d[y]; up[z]++;
                if(rise==1&&(q||above[y])) above[z]=1;
                if(q){
                    if(!det[z]||rise<det[z]) det[z]=rise;
                    if(original[y]) origdet[z]=1;
                }
            }
        }
    }
    for(int i=0;i<3;i++){
        cout<<"depth "<<i<<" tops "<<tops[i]<<" seed repairs "<<repaired[i]
            <<" repairs retaining positivity "<<repairPosAbove[i]
            <<" zero lifts retaining positivity without original detectors "<<neither[i]<<endl;
        for(auto [k,v]:counts) if(k[0]==i)
            cout<<(k[1]?" lift":" all")<<" category "<<k[2]<<" count "<<v<<endl;
    }
    return true;
}
int main(){
    int n,floor; cin>>H>>n>>floor; assert(H.size()==46);
    for(auto &c:C) for(auto &k:c) cin>>k;
    for(int j=0;j<46;j++) s[j]=H[j]-'0';
    unordered_set<P,Hash> xs;
    for(int i=0;i<n;i++){P v; cin>>v[0]>>v[1]>>v[2]; xs.insert(v);}
    if(!scan(floor,xs)) scan(36,xs);
}
'''
h='01212'*9+'1'; x='212'+'012'*11
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp); (p/'scan.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow',str(p/'scan.cpp'),
                    '-o',str(p/'scan')],check=True)
    for m,C,floor in [
        ('(2,6,6)',((2,0,-3),(0,2,-3),(-1,-1,2)),0),
        ('(2,infinity,6)',((2,0,-2),(0,2,-3),(-2,-1,2)),0),
        ('(6,3,6)',((2,-3,-1),(-1,2,-1),(-1,-3,2)),36)]:
        Hs=lifts(C,h) if floor==0 else {prod(C,map(int,h)):h}
        Xs=lifts(C,x)
        print(m,"long parents to scan",len(Hs),"distinct base lifts",len(Xs),flush=True)
        for H in Hs.values():
            print(m,"parent",H,flush=True)
            data='\n'.join([f'{H} {len(Xs)} {floor}',
                *(' '.join(map(str,row)) for row in C),
                *(' '.join(map(str,v)) for v in Xs)])+'\n'
            subprocess.run([str(p/'scan')],input=data,text=True,check=True)
```
