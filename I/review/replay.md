# 第一篇独立复放

执行 Sol，方案及验收 Astra。入口为 E 盘项目 `work`，仅把下列四份原脚本复制到 `papers/_tmp/paper-I-replay`。逐一审查了导入和写入行为，四份脚本均仅向 stdout 输出。用 Python 3.12 的 `-B` 模式运行，stdout/stderr、UTC 时间和退出码保存在 `papers/checks`。旧稿和旧脚本均保留。

| 入口 | UTC 时间 | 结果 |
| --- | --- | --- |
| `work/check_coefficients.py` | 08:31:09.9–08:31:10.941 | 64 组、4016 个精确恒等式、207 次零输出检查、1586 个非零中间常数 |
| `work/check_inverse_step.py` | 08:31:10.941–08:31:11.398 | 依次减半的残差比为 4.013243、4.006617、4.003307，符合二次残差 |
| `work/check_response.py` | 08:31:11.399–08:31:12.585 | 7 个 Fibonacci 代表频率，末频率最大误差 3.03e−7，三阶差分误差约 2.58e−7 |
| `work/radius-prior-art-audit/check_radius.py` | 08:31:12.586–08:31:22.265 | 45 对角模量、315 间距、24 混合共振递推、45 整数差分矩和 1 固定移位负控通过 |

前两项日志在 `papers/checks/check_coefficients.log`、`check_inverse_step.log`，后两项在 `check_response.log`、`check_radius.log`。四份日志退出码为 0。第一次启动用错了隔离目录至日志目录的相对层级，未成功保存输出；改为在进入隔离目录之前解析日志的绝对位置，并完整复跑。

另从两份隔离副本分别删除通量常数和改反逆重参数方向。前者使零模兼容断言失败，后者将残差降阶比从约 4 降到约 2。两项都以断言失败结束，见 `papers/checks/paper-I-negative-controls.json` 及对应日志。固定移位反例的单点结果仅为真实上确界的约 8.97e−6。

源脚本 SHA-256

- `check_coefficients.py` `f0702786cc34e2609da2cd9ca70c4f79cb718da69fa5cfe04ce3e2d6e9adbf44`
- `check_inverse_step.py` `f8f838d6f213b2f5ad7381998d616febb519203e4677a8dfb95d1fa97ec84f05`
- `check_response.py` `fe81018ded4b9425cbc589cee0b2d088aaa026908f054b71dc3629891e178436`
- `radius-prior-art-audit/check_radius.py` `574f1e76d52ae4d5a3fcba362d8cdd5485444fc17cf9a78d4519af62f96e6d36`

这些有限复放覆盖低阶共振、均值兼容、Newton 单步和半径模量的代表分支。全无理数、全频率的解析估计，历史优先权，及正文逐条证明均未由这些脚本验证。

