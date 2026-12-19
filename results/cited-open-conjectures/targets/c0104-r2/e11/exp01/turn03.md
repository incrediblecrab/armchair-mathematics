```python
from pathlib import Path
import subprocess, time

work = Path("/home/runner/work/_temp/w/.sgs_bordered_g_z4ic0a")
if not (work/"scan.cpp").is_file():
    print("Previous source did not persist; a self-contained rank-24 run is needed.", flush=True)
else:
    driver = r'''
#define main previous_main
#include "scan.cpp"
#undef main
#include <filesystem>
#include <cstdint>
namespace fs=std::filesystem;
string part(int s,int lo){return "s"+to_string(s)+"-y"+to_string(lo)+".raw";}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int s=atoi(argv[1]),lo=atoi(argv[3]),hi=atoi(argv[4]);
    Case c(24,s);int N=(c.D-c.n)/2+2,K=2*s-1;
    string mode=argv[2];
    if(mode=="nodes"){
        if(lo%32 || hi!=min(lo+32,N))return 2;
        vector<V> cols(K);
        for(int y=lo;y<hi;++y){
            auto v=c.node(y);
            for(int j=0;j<K;++j)cols[j].push_back(std::move(v[j]));
        }
        auto name=part(s,lo),tmp=name+".partial";
        FILE* f=fopen(tmp.c_str(),"wb");
        if(!f)throw runtime_error("cannot open node block");
        vector<int64_t> offsets(K+1,0);
        if(fwrite(offsets.data(),sizeof(int64_t),K+1,f)!=size_t(K+1))throw runtime_error("write header");
        for(int j=0;j<K;++j){
            offsets[j]=ftell(f);
            for(const auto& z:cols[j])
                if(!mpz_out_raw(f,z.get_mpz_t()))throw runtime_error("write node");
        }
        offsets[K]=ftell(f);rewind(f);
        if(fwrite(offsets.data(),sizeof(int64_t),K+1,f)!=size_t(K+1) || fclose(f))throw runtime_error("commit block");
        fs::rename(tmp,name);
        return 0;
    }
    if(mode!="coeff" || lo<0 || hi>K || lo>=hi)return 2;
    vector<V> data(hi-lo);
    for(int y=0;y<N;y+=32){
        FILE* f=fopen(part(s,y).c_str(),"rb");if(!f)throw runtime_error("missing block");
        vector<int64_t> offsets(K+1);
        if(fread(offsets.data(),sizeof(int64_t),K+1,f)!=size_t(K+1))throw runtime_error("read header");
        if(fseek(f,offsets[lo],SEEK_SET))throw runtime_error("seek");
        for(int k=lo;k<hi;++k){
            for(int j=y;j<min(y+32,N);++j){
                Z z;if(!mpz_inp_raw(z.get_mpz_t(),f))throw runtime_error("read node");
                data[k-lo].push_back(std::move(z));
            }
            if(ftell(f)!=offsets[k+1])throw runtime_error("incorrect block alignment");
        }
        fclose(f);
    }
    array<long,3> pos{},zero{},auxneg{};
    for(int k=lo;k<hi;++k){
        int p=(k+1)/2,h=k==0?0:1+(k-1)%2,t=c.n+h,m=c.D-t;
        auto a=interp(std::move(data[k-lo]),m/2);
        for(const auto& z:a)auxneg[h]+=(z<0)*(k==0?s-1:1);
        auto b=monomials(a,m);
        // Independent binomial-basis conversion for one interior coefficient per column.
        int v=m/3;Z check=0,w;
        for(int j=0;j<=v;++j){
            mpz_bin_uiui(w.get_mpz_t(),m-2*j,v-j);addmul(check,w,a[j]);
        }
        if(check!=b[v])throw runtime_error("binomial rehomogenization mismatch");
        for(v=0;v<=m/2;++v){
            int mult=(2*v==m?1:2)*(k==0?s-1:1);
            if(b[v]<0){
                cout<<"CANDIDATE r,s,p,t,u,v,c = "<<24<<","<<s<<","<<max(1,p)<<","
                    <<t<<","<<m-v<<","<<v<<","<<b[v]<<endl;
                return 3;
            }
            pos[h]+=mult*(b[v]>0);zero[h]+=mult*(b[v]==0);
        }
    }
    cout<<"r,s,D,cols="<<24<<","<<s<<","<<c.D<<",["<<lo<<","<<hi<<")";
    for(int h=0;h<3;++h)cout<<" (+,0,aux-)="<<pos[h]<<","<<zero[h]<<","<<auxneg[h];
    cout<<endl;
    return 0;
}
'''
    (work/"blocks.cpp").write_text(driver)
    build = subprocess.run(["g++","-std=c++17","-O3","blocks.cpp","-lgmpxx","-lgmp","-o","blocks"],
                           cwd=work,capture_output=True,text=True)
    if build.returncode:
        raise RuntimeError(build.stderr)
    helper = r'''
from pathlib import Path
import subprocess, time
work = Path(__file__).resolve().parent
def run(budget=245):
    start=time.monotonic()
    for s in (2,24,48):
        n=23
        D=n*s+sum(2*k+24*(3*k>=n)+48*(3*k>=2*n) for k in range(n))
        N=(D-n)//2+2
        for y in range(0,N,32):
            if (work/f"s{s}-y{y}.raw").exists():continue
            if time.monotonic()-start>=budget:return
            end=min(y+32,N)
            subprocess.run([str(work/"blocks"),str(s),"nodes",str(y),str(end)],cwd=work,check=True)
            print(f"s={s}: stored nodes through {end-1}/{N-1}, elapsed={time.monotonic()-start:.1f}s",flush=True)
        for k in range(0,2*s-1,4):
            path=work/f"s{s}-c{k}.txt"
            if path.exists():continue
            if time.monotonic()-start>=budget:return
            end=min(k+4,2*s-1)
            p=subprocess.run([str(work/"blocks"),str(s),"coeff",str(k),str(end)],
                             cwd=work,stdout=subprocess.PIPE,text=True)
            print(p.stdout.strip(),flush=True)
            if p.returncode:raise SystemExit(p.returncode)
            path.write_text(p.stdout)
    print("All requested ranks complete.",flush=True)
if __name__=="__main__":run()
'''
    (work/"advance.py").write_text(helper)
    subprocess.run(["python",str(work/"advance.py")],check=True)
```
