```python
from pathlib import Path
import subprocess, time

w = Path("tri_patch_1618")
t = time.monotonic()
subprocess.run(["./gen","17","18"], cwd=w, check=True)
(w/"color.hpp").write_text(r'''
#include <vector>
#include <map>
#include <numeric>
#include <cstring>
#define main generator_main
#include "gen.cpp"
#undef main
int pc(M x){return __builtin_popcount(x);}
int low(M x){return __builtin_ctz(x);}
M bit(int i){return M(1)<<i;}
struct Patch{
    G g;
    int n,t=0;
    M all,fa[32]{},inc[K]{},ALLF;
    Patch(const G& in):g(in),n(g.n),all(bit(n)-1){
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int a=g.a[v][j],b=g.a[v][(j+1)%g.d[v]];
            if(min(a,b)<=v)continue;
            fa[t]=bit(v)|bit(a)|bit(b);
            for(int z:{v,a,b})inc[z]|=bit(t);
            t++;
        }
        assert(t==2*n-4);ALLF=~M(0)>>(32-t);
    }
    M incident(M S) const {
        M r=0;while(S){r|=inc[low(S)];S&=S-1;}return r;
    }
};
struct Witness{
    M bad=0,def=0;array<B,K> c{};
};
Witness inspect(const Patch& p,const array<B,K>& c){
    Witness w;w.c=c;
    for(int i=0;i<p.t;i++){
        M m=p.fa[i],s=0;while(m){s|=bit(c[low(m)]);m&=m-1;}
        if(pc(s)<3)w.bad|=bit(i);
    }
    for(int i=0;i<p.n;i++){
        M m=p.g.nb[i],s=0;while(m){s|=bit(c[low(m)]);m&=m-1;}
        if(pc(s)<3)w.def|=bit(i);
    }
    return w;
}
struct Search{
    const Patch& p;
    M adj[K]{}, face, want, classes[4]{};
    array<B,K> c{};
    B dom[K]{};
    vector<Witness> props;
    Witness answer;
    bool proper;
    int sols=0;
    Search(const Patch& P,M f,M v,bool prop=false):p(P),face(f),want(v),proper(prop){
        for(M m=f;m;m&=m-1){
            M tri=p.fa[low(m)];
            for(M k=tri;k;k&=k-1){int z=low(k);adj[z]|=tri^bit(z);}
        }
        memset(dom,15,p.n);
    }
    bool run(){
        assert(face);M un=p.all;
        int col=0;
        for(M m=p.fa[low(face)];m;m&=m-1,col++){
            int z=low(m);un^=bit(z);classes[col]|=bit(z);c[z]=col;
            for(M k=adj[z];k;k&=k-1)dom[low(k)]&=~bit(col);
        }
        return dfs(un);
    }
    bool dfs(M un){
        if(!un){
            sols++;
            Witness w=inspect(p,c);
            assert(!(w.bad&face));
            if(w.def&want)return false;
            if(!proper){answer=w;return true;}
            assert(!w.bad);
            for(auto& h:props)if(!(h.def&~w.def))return false;
            props.erase(remove_if(props.begin(),props.end(),[&](const Witness& h){
                return !(w.def&~h.def);}),props.end());
            props.push_back(w);
            return !w.def;
        }
        if(want){
            for(M k=want;k;k&=k-1){
                M a=p.g.nb[low(k)];int left=pc(a&un);
                if(left>=3)continue;
                int col=0;for(int j=0;j<4;j++)col+=bool(a&classes[j]);
                if(left+col<3)return false;
            }
        }
        int best=0,bv=-1;
        for(M m=un;m;m&=m-1){
            int z=low(m);int score=(5-pc(dom[z]))*32+pc(adj[z]&un);
            if(score>best){best=score;bv=z;}
        }
        int v=bv; M b=bit(v),rest=un^b;
        for(M colors=dom[v];colors;colors&=colors-1){
            int h=low(colors); M cb=bit(h),chg=0; bool ok=true;
            for(M m=rest&adj[v];m;m&=m-1){
                int z=low(m);
                if(dom[z]&cb){chg|=bit(z);dom[z]^=cb;if(!dom[z]){ok=false;break;}}
            }
            c[v]=h;classes[h]|=b;
            if(ok && dfs(rest))return true;
            classes[h]^=b;
            for(M m=chg;m;m&=m-1)dom[low(m)]|=cb;
        }
        return false;
    }
};
vector<M> trans(const vector<Witness>& props){
    vector<M> hit{0},tmp;
    for(auto& w:props){
        tmp.clear();
        for(M x:hit){
            if(x&w.def)tmp.push_back(x);
            else for(M d=w.def;d;d&=d-1)tmp.push_back(x|(d&-d));
        }
        sort(tmp.begin(),tmp.end(),[](M a,M b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
        hit.clear();
        for(M x:tmp){
            bool ok=true; for(M y:hit)if(!(y&~x)){ok=false;break;}
            if(ok)hit.push_back(x);
        }
    }
    return hit;
}
''')
(w/"pilot.cpp").write_text(r'''
#include "color.hpp"
int main(int argc,char**argv){
    int n=atoi(argv[1]),limit=atoi(argv[2]);
    ifstream in(fn(n),ios::binary);assert(in);G g;
    int count=0,uni=0;long long np=0,nh=0,sw=0,fails=0,failedgraphs=0;
    int maxhit=0,maxp=0;
    while(count<limit && g.load(in,n)){
        Patch p(g); Search s(p,p.ALLF,0,true);
        count++;bool ok=s.run();if(ok){uni++;continue;}
        assert(!s.props.empty());np+=s.props.size();maxp=max(maxp,(int)s.props.size());
        auto hit=trans(s.props);nh+=hit.size();maxhit=max(maxhit,(int)hit.size());
        vector<Witness> pool;bool fail=false;
        for(M u:hit){
            M need=p.ALLF^p.incident(u), out=p.ALLF;
            for(auto& w:pool)if(!(need&w.bad))out&=w.bad;
            while(out){
                M f=out&-out;
                Search q(p,need|f,p.all);
                if(!q.run()){fails++;out^=f;fail=true;continue;}
                assert(!q.answer.def && !(q.answer.bad&(need|f)));
                pool.push_back(q.answer);sw++;out&=q.answer.bad;
            }
        }
        failedgraphs+=fail;
    }
    cout<<"n "<<n<<" tested "<<count<<" universal "<<uni
        <<" minimal proper defect masks total/max "<<np<<"/"<<maxp
        <<" minimal transversals total/max "<<nh<<"/"<<maxhit
        <<" all-good witnesses "<<sw<<" stronger-test misses "<<fails
        <<" parents with misses "<<failedgraphs<<endl;
}
''')
subprocess.run(["g++","-std=c++17","-O3","pilot.cpp","-o","pilot"],cwd=w,check=True)
p=subprocess.run(["./pilot","16","30926"],cwd=w,capture_output=True,text=True,timeout=195)
print(p.stdout,p.stderr,"elapsed",round(time.monotonic()-t,2))
```
