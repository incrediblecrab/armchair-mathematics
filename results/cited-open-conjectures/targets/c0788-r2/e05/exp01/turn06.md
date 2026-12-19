```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

payload = r"""c-k$KO^%~55QPn7_5?<=2GgB2wn^6M*z9{^D+iz^-2Vtu?=_0_sr0H`za*yAnkuf30gP&=E9?~St@)KAyeUyh^djD*)fr>c8V1-8QoUxytJ50e02`5Onp@Ma3Gr(}{F=UI@Np)o;O&#8p6Sb&-%oaxy$0Sg9+A~GFYxAt-Wzge2n#qZ8D&#ugJ89gF(c=R>`9wBMb2K8Vv_y}@-GGXd(swEG3Ac@;ItIf3I**aP~$l|_+wWQtUt=*p%qK4;KgvH#()uQ)n;{Wti&&KuqSQd4hwf!l0gQgzE$d5%oWH-Ngs&Bo=;?7u<ak(!kw42FwY%Tz@AjE)@sO(91E{gc$bneK;d;tLK82iQ-_xy4%Yq^be8Z6I?K56USM_E!WlMi2SULGH(aeJ?Z*9Y8!48gSMW^QM%r42MocXhIpsoKM{I6je?hn<r%%w)_J72UT36hBP~Up=BYrrjigvCxQeMa_SbdU<gumK}gbfvgXsBG#n_St$Z6aqVn582}<qX}^ivof#GYD@j-?X3Do;;~!+!3rN(t{24R&~o5*2S(GvJ?I#WTUcC0Y{M@3fPH^Eo^HJcBID4)Rn3@dfC6Qe{cq?`XBZX-n{sm7YFO<9ndpa`!}!u#`U{hC!Z$Jlc86Jx!UI{%x0gF2dt;vongD-Ae2G#>>imx*g7IvO{52FOS;`VonrT_i!}#OW6+fY+li!dwtK+TdvJ``S7&ng4~163dH"""
data = zlib.decompress(base64.b85decode(payload))
assert len(data) == 213*6

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
using M=uint32_t;
int pc(M m){return __builtin_popcount(m);}
int bit(M m){return __builtin_ctz(m);}
constexpr U rep=0x0001000100010001ULL, valid=4095*rep;
U ry(U v,int j){
    U low=((U(1)<<j)-1)*rep;
    return ((v<<j)&(valid^low))|((v>>(12-j))&low);
}
U rx(U v,int r){return r?((v<<(16*r))|(v>>(64-16*r))):v;}
struct Opt{array<int,4> c;int w[7][4],img[12][32];};
vector<Opt> opts[7];
void options(){
    for(int bits=0;bits<256;bits++){
        Opt o{};int n=0;
        for(int r=0;r<4;r++){o.c[r]=(bits>>(6-2*r))&3;n+=o.c[r];}
        if(n>6)continue;
        for(auto& row:o.w)fill(row,row+4,-1);
        auto [a,b,c,d]=o.c;
        for(int i=0;i<=a;i++)for(int j=0;j<=b;j++)
        for(int k=0;k<=c;k++)for(int l=0;l<=d;l++){
            int& w=o.w[i+j+k+l][(j+2*k+3*l)%4];
            w=max(w,min(2,i*(a-i)+j*(b-j)+k*(c-k)+l*(d-l)));
        }
        opts[n].push_back(o);
    }
    for(auto& v:opts)for(auto& o:v)for(int y=0;y<12;y++)for(int t=0;t<32;t++){
        array<int,4> p;
        for(int r=0;r<4;r++)p[((1+2*(t/16))*r+(t/4%4)*y+t%4)%4]=o.c[r];
        auto it=find_if(v.begin(),v.end(),[&](const Opt& a){return a.c==p;});
        assert(it!=v.end());o.img[y][t]=it-v.begin();
    }
}

struct Pt{int r,y,x;};
using Set=array<Pt,25>;
int coefficient(const Set& A){
    int d[13][12][12]{};d[0][0][0]=1;
    for(auto p:A)for(int k=12;k>0;k--)for(int h=0;h<12;h++)for(int x=0;x<12;x++)
        d[k][(h+p.y)%12][(x+p.x)%12]+=d[k-1][h][x];
    int total=0;for(auto& row:d[12])for(int v:row)total+=v;
    assert(total==5200300);return d[12][0][0];
}
int independent(const Set& A){
    int d[14][12][12]{},ans=0;
    for(int side=0;side<2;side++){
        int n=side?13:12,off=side?12:0;
        for(M m=0;m<(1u<<n);m++){
            int x=0,y=0,k=pc(m);if(k>12)continue;
            for(M b=m;b;b&=b-1){auto p=A[off+bit(b)];x+=p.x;y+=p.y;}
            if(side)ans+=d[12-k][(1200-x)%12][(1200-y)%12];
            else d[k][x%12][y%12]++;
        }
    }
    return ans;
}

// A zero-free lift must satisfy L^2=1 in F3 for every projected-zero
// twelve-subset, and (x_i-x_j)^2=1 for distinct slots of one cell.
// Translation and a horizontal shear modulo 3 pin two slots to zero.
constexpr int dim=276, words=5;
struct Eq{M plus,minus;};
struct Packed{U p[words]{},m[words]{};};
struct History{Eq e;int sign;signed char par[dim+1];};
struct Quad{
    const Set& A;
    int idx[25],col[23][23],owner[dim],rank=0,certsize=0;
    Packed basis[dim];
    History history[dim+1];
    Quad(const Set& a):A(a){
        int j=1;while(j<25&&a[j].y%3==a[0].y%3)j++;
        assert(j<25);
        int n=0;
        for(int i=0;i<25;i++)idx[i]=(i==0||i==j)?-1:n++;
        int c=0;
        for(int i=0;i<n;i++)for(int k=i;k<n;k++)col[i][k]=col[k][i]=c++;
        assert(c==dim);fill(owner,owner+dim,-1);
    }
    void verify(int last){
        // Independently expand the dual certificate, then re-form ALL
        // scalar coefficients from the original point-index vectors.
        int a[dim+1]{},sum=0,g[23][23]{};a[last]=1;
        for(int i=last;i>=0;i--){
            const auto& H=history[i];int v=a[i]*H.sign%3;
            if(!v)continue;
            certsize++;sum+=v;
            for(int j=0;j<i;j++)a[j]=(a[j]+v*H.par[j])%3;
            int z[23]{},sy=0,sr=0;
            Eq e=H.e;
            for(int k=0;k<25;k++){
                int f=int((e.plus>>k)&1)-int((e.minus>>k)&1);
                if(idx[k]>=0)z[idx[k]]=f;
                sy+=f*A[k].y;sr+=f*A[k].r;
            }
            if(e.minus){
                assert(pc(e.plus)==1&&pc(e.minus)==1&&!(e.plus&e.minus)&&sy==0&&sr==0);
            }else assert(pc(e.plus)==12&&sy%12==0&&sr%4==0);
            for(int j=0;j<23;j++)for(int k=j;k<23;k++)g[j][k]+=v*z[j]*z[k];
        }
        assert(sum%3!=0);
        for(auto& row:g)for(int v:row)assert(v%3==0);
    }
    bool insert(Eq e){
        Packed x;M mask=e.plus|e.minus;
        for(M a=mask;a;a&=a-1){
            int i=bit(a),u=idx[i];if(u<0)continue;
            for(M b=a;b;b&=b-1){
                int j=bit(b),v=idx[j];if(v<0)continue;
                int t=col[u][v];bool neg=((e.minus>>i)^(e.minus>>j))&1;
                (neg?x.m:x.p)[t/64]|=U(1)<<(t%64);
            }
        }
        x.p[dim/64]|=U(1)<<(dim%64);
        auto& H=history[rank];fill(H.par,H.par+rank,0);
        for(int w=0;w<words;w++){
            while(U has=x.p[w]|x.m[w]){
                int k=__builtin_ctzll(has),j=64*w+k;
                bool neg=(x.m[w]>>k)&1;
                if(j==dim||owner[j]<0){
                    H.e=e;H.sign=neg?-1:1;
                    if(j==dim){verify(rank);return true;}
                    if(neg)swap(x.p,x.m);
                    basis[j]=x;owner[j]=rank++;return false;
                }
                H.par[owner[j]]=neg?1:-1;
                const auto& b=basis[j];
                for(int l=w;l<words;l++){
                    U p=x.p[l],m=x.m[l],s=neg?b.p[l]:b.m[l],t=neg?b.m[l]:b.p[l];
                    U z=~(p|m),v=~(s|t);
                    x.p[l]=(p&v)|(s&z)|(m&t);x.m[l]=(m&v)|(t&z)|(p&s);
                }
            }
        }
        return false;
    }
    bool run(){
        for(int i=0;i<25;i++)for(int j=0;j<i;j++)
            if(A[i].r==A[j].r&&A[i].y==A[j].y&&insert({1u<<i,1u<<j}))return true;
        array<vector<int>,13*48> by;
        int need[4096];
        for(int side=0;side<2;side++){
            int n=side?12:13,off=side?0:12;
            int y[8192]{},r[8192]{};
            for(int m=0;m<(1<<n);m++){
                if(m){int p=m&(m-1),i=off+bit(m);
                    y[m]=(y[p]+A[i].y)%12;r[m]=(r[p]+A[i].r)%4;}
                int k=pc(m);if(k>12)continue;
                if(!side)by[k*48+4*y[m]+r[m]].push_back(m);
                else need[m]=(12-k)*48+4*((12-y[m])%12)+(4-r[m])%4;
            }
        }
        mt19937 rng(261119508);
        for(int t=0;t<800;t++){
            M a=rng()&4095;auto& v=by[need[a]];if(v.empty())continue;
            M m=a|(M(v[rng()%v.size()])<<12);
            if(insert({m,0}))return true;
        }
        return false;
    }
};

int profid;
struct Stats{
    U orbits=0,labeled=0,lifts=0,proved=0,provedlifts=0,unproved=0;
    int lo=INT32_MAX,hi=0,mincert=1000,maxcert=0;Set best{};
} stats[7];
struct DP{U b[13][3]{};};
struct Search{
    int n,m,h[12],c[12],mass[13]{},choice[12]{},need[13][13]{};
    Search(const array<int,12>& profile){
        vector<pair<int,int>> v;
        for(int y=0;y<12;y++)if(profile[y])v.push_back({profile[y],y});
        sort(v.rbegin(),v.rend());n=v.size();m=v[0].first;
        int suf[13][13]{};suf[n][0]=1;
        for(int i=n-1;i>=0;i--){c[i]=v[i].first;h[i]=v[i].second;
            for(int k=0;k<=12;k++)for(int j=0;j<=min(k,c[i]);j++){
                int s=j*h[i]%12,b=suf[i+1][k-j];
                suf[i][k]|=((b<<s)|(b>>(12-s)))&4095;
            }
        }
        for(int i=0;i<n;i++)mass[i+1]=mass[i]+c[i];
        for(int i=0;i<=n;i++)for(int k=0;k<=12;k++)for(int y=0;y<12;y++)
            if(suf[i][12-k]>>((12-y)%12)&1)need[i][k]|=1<<y;
    }
    void leaf(M stab){
        Set a{};int size=0;U lifts=1;
        for(int i=0;i<n;i++)for(int r=0;r<4;r++){
            int q=opts[c[i]][choice[i]].c[r];
            if(q==1||q==2)lifts*=3;
            for(int j=0;j<q;j++){
                int z=(h[i]*h[i]+r*r+h[i]*r+j)%3,x=r;
                while(x%3!=z)x+=4;
                a[size++]={r,h[i],x};
            }
        }
        assert(size==25);auto& s=stats[m];int orbit=32/pc(stab);
        s.orbits++;s.labeled+=orbit;s.lifts+=orbit*lifts;
        int value=coefficient(a);
        if(value<s.lo){s.lo=value;s.best=a;}s.hi=max(s.hi,value);
        if(!value){assert(independent(a)==0);cout<<"COUNTEREXAMPLE:";
            for(auto p:a)cout<<" ("<<p.x<<","<<p.y<<")";cout<<endl;exit(0);}
        Quad q(a);
        if(q.run()){
            s.proved++;s.provedlifts+=orbit*lifts;
            s.mincert=min(s.mincert,q.certsize);s.maxcert=max(s.maxcert,q.certsize);
        }else{
            if(s.unproved<2){
                cout<<"Uncertified profile "<<profid<<" rank "<<q.rank<<" cells";
                for(int i=0;i<n;i++){
                    cout<<" "<<h[i]<<":";for(int z:opts[c[i]][choice[i]].c)cout<<z;
                }
                cout<<endl;
            }
            s.unproved++;
        }
    }
    void dfs(int i,M stab,const DP& d){
        if(d.b[12][2]&1)return;
        for(int k=0;k<=min(12,mass[i]);k++){
            U b=d.b[k][2];b&=b>>32;b&=b>>16;
            if(b&need[i][k])return;
        }
        if(i==n){leaf(stab);return;}
        auto& v=opts[c[i]];
        for(int j=0;j<int(v.size());j++){
            auto& o=v[j];M sub=0;bool win=true;
            for(M q=stab;q;q&=q-1){int t=bit(q),p=o.img[h[i]][t];
                if(p>j){win=false;break;}if(p==j)sub|=1u<<t;}
            if(!win)continue;
            DP e;
            for(int l=0;l<=c[i];l++)for(int k=0;k<=min(12-l,mass[i]);k++){
                U x[3];for(int t=0;t<3;t++)x[t]=ry(d.b[k][t],l*h[i]%12);
                for(int r=0;r<4;r++)if(o.w[l][r]>=0)
                    for(int t=0;t<3;t++)e.b[k+l][t]|=rx(x[max(0,t-o.w[l][r])],r);
            }
            choice[i]=j;dfs(i+1,sub,e);
        }
    }
};
int main(){
    options();ifstream f("profiles",ios::binary);
    for(profid=0;profid<213;profid++){
        array<int,12> c;for(int j=0;j<12;j+=2){
            int b=f.get();assert(b>=0);c[j]=b/16;c[j+1]=b%16;
        }
        Search s(c);DP d;d.b[0][0]=1;s.dfs(0,UINT32_MAX,d);
    }
    assert(stats[4].orbits==780&&stats[5].orbits==2584&&stats[6].orbits==0);
    for(int m=4;m<=5;m++){
        auto& s=stats[m];assert(independent(s.best)==s.lo);
        cout<<"maxrow="<<m<<" refinement orbits/labeled "<<s.orbits<<"/"<<s.labeled
            <<" total distinct lifts over labeled refinements "<<s.lifts
            <<"; dual-certified orbits/lifts "<<s.proved<<"/"<<s.provedlifts
            <<" uncertified orbits "<<s.unproved<<" verified dual support range "
            <<s.mincert<<".."<<s.maxcert<<"; representative coefficient range "<<s.lo<<".."<<s.hi<<endl;
        cout<<"Representative attaining sample minimum:";
        for(auto p:s.best)cout<<" ("<<p.x<<","<<p.y<<")";cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as folder:
    w = Path(folder)
    (w/"profiles").write_bytes(data)
    (w/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc,"-std=c++17","-O3","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],cwd=w,check=True)
```
