import tkinter as tk
from tkinter import ttk, scrolledtext, messagebox

class MIC1Simulator:
    def __init__(self, root):
        self.root = root
        self.root.title("Simulador MIC-1 - Arquitetura de Computadores")
        self.root.geometry("1350x850")
        self.root.configure(bg="#1e1e1e")

        # Registradores
        self.PC = 0
        self.AC = 0
        self.SP = 4095
        self.IR = 0
        self.TIR = 0
        self.A = 0
        self.B = 0
        self.C = 0
        self.D = 0
        self.E = 0
        self.F = 0
        self.MAR = 0
        self.MBR = 0

        # Flags ALU
        self.N = False
        self.Z = False

        # Memória Principal (16 bits, 4096 palavras)
        self.memory = [0] * 4096

        # Microprograma
        self.microprogram = self.load_microprogram()

        # Máscaras
        self.amask = 0x0FFF          
        self.smask = 0x00FF          

        # Controle de execução
        self.running = False
        self.delay_ms = 500
        self.current_micro_addr = 0
        self.compiled_code = []

        self.setup_gui()
        self.define_examples()

    
    #MICROPROGRAMA 
    
    def load_microprogram(self):
        micro = [None] * 256
        def set_micro(addr, action, next_addr, cond=None):
            micro[addr] = (action, next_addr, cond)

        # Busca
        set_micro(0, "mar:=pc; rd;", 1)
        set_micro(1, "pc:=pc + 1; rd;", 2)
        set_micro(2, "ir:=mbr; if n then goto 28;", 3, "n")

        # Identifica opcode
        set_micro(3, "tir:=lshift(ir + ir); if n then goto 19;", 4, "n")
        set_micro(4, "tir:=lshift(tir); if n then goto 11;", 5, "n")
        set_micro(5, "tir:=lshift(tir); if n then goto 9;", 6, "n")

        # LODD
        set_micro(6, "mar:=ir; rd;", 7)
        set_micro(7, "rd;", 8)
        set_micro(8, "ac:=mbr; goto 0;", 0)

        # STOD
        set_micro(9, "mar:=ir; mbr:=ac; wr;", 10)
        set_micro(10, "wr; goto 0;", 0)

        # ADDD
        set_micro(11, "tir:=lshift(tir); if n then goto 15;", 12, "n")
        set_micro(12, "mar:=ir; rd;", 13)
        set_micro(13, "rd;", 14)
        set_micro(14, "ac:=mbr + ac; goto 0;", 0)

        # SUBD
        set_micro(15, "mar:=ir; rd;", 16)
        set_micro(16, "ac:=ac + 1; rd;", 17) # rd; é o 'wait state'
        set_micro(17, "a:=inv(mbr);", 18)
        set_micro(18, "ac:=ac + a; goto 0;", 0)

        # Jumps
        set_micro(19, "tir:=lshift(tir); if n then goto 25;", 20, "n")
        set_micro(20, "tir:=lshift(tir); if n then goto 23;", 21, "n")
        set_micro(21, "alu:=ac; if n then goto 0;", 22, "n")   # JPOS
        set_micro(22, "pc:=band(ir,amask); goto 0;", 0)
        set_micro(23, "alu:=ac; if z then goto 22;", 24, "z")   # JZER
        set_micro(24, "goto 0;", 0)
        set_micro(25, "tir:=lshift(tir); if n then goto 27;", 26, "n")
        set_micro(26, "pc:=band(ir,amask); goto 0;", 0)        # JUMP
        # LOCO
        set_micro(27, "ac:=band(ir,smask); goto 0;", 0)

        # LODL/STOL/ADDL/SUBL
        set_micro(28, "tir:=lshift(ir + ir); if n then goto 40;", 29, "n")
        set_micro(29, "tir:=lshift(tir); if n then goto 35;", 30, "n")
        set_micro(30, "tir:=lshift(tir); if n then goto 33;", 31, "n")
        set_micro(31, "a:=band(ir, amask) + sp; mar:=a; rd; goto 7;", 7)    # LODL
        set_micro(33, "a:=band(ir, amask) + sp; mar:=a; mbr:=ac; wr; goto 10;", 10)  # STOL
        set_micro(35, "tir:=lshift(tir); if n then goto 38;", 36, "n")
        set_micro(36, "a:=band(ir, amask) + sp; mar:=a; rd; goto 13;", 13)  # ADDL
        set_micro(38, "a:=band(ir, amask) + sp; mar:=a; rd; goto 16;", 16)  # SUBL

        # JNEG / JNZE
        set_micro(40, "tir:=lshift(tir); if n then goto 46;", 41, "n")
        set_micro(41, "tir:=lshift(tir); if n then goto 44;", 42, "n")
        set_micro(42, "alu:=ac; if n then goto 22;", 43, "n")  # JNEG
        set_micro(43, "goto 0;", 0)
        set_micro(44, "alu:=ac; if z then goto 0;", 45, "z")   # JNZE
        set_micro(45, "pc:=band(ir,amask); goto 0;", 0)

        # CALL
        set_micro(46, "tir:=lshift(tir); if n then goto 50;", 47, "n")
        set_micro(47, "sp:=sp + (-1);", 48)
        set_micro(48, "mar:=sp; mbr:=pc; wr;", 49)
        set_micro(49, "pc:=band(ir,amask); wr; goto 0;", 0)

        # PSHI / POPI / PUSH / POP / RETN / SWAP / INSP / DESP
        set_micro(50, "tir:=lshift(tir); if n then goto 65;", 51, "n")
        set_micro(51, "tir:=lshift(tir); if n then goto 59;", 52, "n")
        set_micro(52, "tir:=lshift(tir); if n then goto 56;", 53, "n")
        set_micro(53, "mar:=ac; rd;", 54)                     # PSHI
        set_micro(54, "sp:=sp + (-1); rd;", 55)
        set_micro(55, "mar:=sp; wr; goto 10;", 10)
        set_micro(56, "mar:=sp; sp:=sp + 1; rd;", 57)          # POPI
        set_micro(57, "rd;", 58)
        set_micro(58, "mar:=ac; wr; goto 10;", 10)
        set_micro(59, "tir:=lshift(tir); if n then goto 62;", 60, "n")
        set_micro(60, "sp:=sp + (-1);", 61)                    # PUSH
        set_micro(61, "mar:=sp; mbr:=ac; wr; goto 10;", 10)
        set_micro(62, "mar:=sp; sp:=sp + 1; rd;", 63)          # POP
        set_micro(63, "rd;", 64)
        set_micro(64, "ac:=mbr; goto 0;", 0)
        set_micro(65, "tir:=lshift(tir); if n then goto 73;", 66, "n")
        set_micro(66, "tir:=lshift(tir); if n then goto 70;", 67, "n")
        set_micro(67, "mar:=sp; sp:=sp + 1; rd;", 68)          # RETN
        set_micro(68, "rd;", 69)
        set_micro(69, "pc:=mbr; goto 0;", 0)
        set_micro(70, "a:=ac;", 71)                            # SWAP
        set_micro(71, "ac:=sp;", 72)
        set_micro(72, "sp:=a; goto 0;", 0)
        set_micro(73, "tir:=lshift(tir); if n then goto 76;", 74, "n")
        set_micro(74, "a:=band(ir,smask);", 75)                # INSP
        set_micro(75, "sp:=sp + a; goto 0;", 0)
        set_micro(76, "a:=band(ir,smask);", 77)                # DESP
        set_micro(77, "a:=inv(a);", 78)
        set_micro(78, "a:=a + 1; goto 75;", 75)

        return micro


    def setup_gui(self):
        style = ttk.Style()
        style.theme_use('clam')
        style.configure("TLabel", foreground="#ffffff", background="#1e1e1e", font=("Consolas", 10))
        style.configure("Treeview", background="#2d2d2d", fieldbackground="#2d2d2d", foreground="#ffffff")
        style.map('Treeview', background=[('selected', '#0078d7')])
        style.configure("Reg.TEntry", fieldbackground="#2d2d2d", foreground="#00ff00", insertbackground="white")

        example_frame = tk.LabelFrame(self.root,
                                      text="Carregar Exemplo (Clique para montar + carregar)",
                                      fg="#00ff00", bg="#1e1e1e",
                                      font=("Consolas", 11, "bold"))
        example_frame.pack(fill=tk.X, padx=10, pady=8)

        ttk.Button(example_frame, text="Ex1: Soma Simples (5 + 3)",
                   command=lambda: self.load_and_compile_example(1)).pack(side=tk.LEFT, padx=8, pady=5, expand=True, fill=tk.X)
        ttk.Button(example_frame, text="Ex2: Multiplicação (5 * 4)",
                   command=lambda: self.load_and_compile_example(2)).pack(side=tk.LEFT, padx=8, pady=5, expand=True, fill=tk.X)
        ttk.Button(example_frame, text="Ex3: Soma Recursiva (1 a 5)",
                   command=lambda: self.load_and_compile_example(3)).pack(side=tk.LEFT, padx=8, pady=5, expand=True, fill=tk.X)

        top_frame = tk.Frame(self.root, bg="#1e1e1e")
        top_frame.pack(fill=tk.X, padx=10, pady=5)

        tk.Label(top_frame, text="Assembly:", bg="#1e1e1e", fg="#00ff00",
                 font=("Consolas", 11, "bold")).pack(side=tk.LEFT)
        self.asm_text = scrolledtext.ScrolledText(top_frame, width=50, height=10,
                                                  font=("Consolas", 10), bg="#1e1e1e",
                                                  fg="#ffffff", insertbackground="white")
        self.asm_text.pack(side=tk.LEFT, padx=5, fill=tk.Y)

        tk.Label(top_frame, text="Compilado (Hex):", bg="#1e1e1e", fg="#00ff00",
                 font=("Consolas", 11, "bold")).pack(side=tk.LEFT)
        self.hex_text = scrolledtext.ScrolledText(top_frame, width=30, height=10,
                                                  font=("Consolas", 10), bg="#1e1e1e",
                                                  fg="#a0a0a0", state=tk.DISABLED)
        self.hex_text.pack(side=tk.LEFT, padx=5, fill=tk.Y)

        btn_frame = tk.Frame(top_frame, bg="#1e1e1e")
        btn_frame.pack(side=tk.LEFT, padx=10)
        ttk.Button(btn_frame, text="Montar", command=self.assemble).pack(pady=2, fill=tk.X)
        ttk.Button(btn_frame, text="Carregar na MP", command=self.load_to_memory).pack(pady=2, fill=tk.X)

        mem_frame = tk.LabelFrame(self.root, text="Memória Principal",
                                  fg="#00ff00", bg="#1e1e1e",
                                  font=("Consolas", 11, "bold"))
        mem_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)

        cols = ('Endereço', 'Binário (C2)', 'Decimal', 'Hex')
        self.mem_tree = ttk.Treeview(mem_frame, columns=cols, show='headings', height=12)
        for col in cols:
            self.mem_tree.heading(col, text=col)
            self.mem_tree.column(col, width=130, anchor='center')
        self.mem_tree.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        mem_scroll = ttk.Scrollbar(mem_frame, orient=tk.VERTICAL,
                                   command=self.mem_tree.yview)
        mem_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.mem_tree.configure(yscrollcommand=mem_scroll.set)

        bottom_frame = tk.Frame(self.root, bg="#1e1e1e")
        bottom_frame.pack(fill=tk.X, padx=10, pady=5)

        reg_frame = tk.LabelFrame(bottom_frame, text="Registradores",
                                  fg="#00ff00", bg="#1e1e1e",
                                  font=("Consolas", 11, "bold"))
        reg_frame.pack(side=tk.LEFT, padx=5, fill=tk.Y)

        self.reg_vars = {}
        regs = ["PC", "AC", "SP", "IR", "TIR", "MAR", "MBR",
                "A", "B", "C", "D", "E", "F"]
        for reg in regs:
            row = tk.Frame(reg_frame, bg="#1e1e1e")
            row.pack(fill=tk.X, padx=5, pady=1)
            tk.Label(row, text=f"{reg}:", width=5, bg="#1e1e1e",
                     fg="#ffffff", font=("Consolas", 10)).pack(side=tk.LEFT)
            var = tk.StringVar(value="0"*16)
            self.reg_vars[reg] = var
            entry = ttk.Entry(row, textvariable=var, width=20,
                             font=("Consolas", 9, "bold"),
                             style="Reg.TEntry",
                             state='readonly', justify='center')
            entry.pack(side=tk.LEFT)

        hist_frame = tk.LabelFrame(bottom_frame,
                                   text="Histórico de Microinstruções",
                                   fg="#00ff00", bg="#1e1e1e",
                                   font=("Consolas", 11, "bold"))
        hist_frame.pack(side=tk.LEFT, padx=5, fill=tk.BOTH, expand=True)
        self.hist_text = scrolledtext.ScrolledText(hist_frame, height=10,
                                                   font=("Consolas", 9),
                                                   bg="#1e1e1e", fg="#a0a0a0",
                                                   state=tk.DISABLED)
        self.hist_text.pack(fill=tk.BOTH, expand=True)

        ctrl_frame = tk.LabelFrame(bottom_frame, text="Controles",
                                   fg="#00ff00", bg="#1e1e1e",
                                   font=("Consolas", 11, "bold"))
        ctrl_frame.pack(side=tk.RIGHT, padx=5, fill=tk.Y)

        ttk.Button(ctrl_frame, text="Executar", command=self.run).pack(pady=3, fill=tk.X)
        ttk.Button(ctrl_frame, text="Passo-a-Passo", command=self.step).pack(pady=3, fill=tk.X)
        ttk.Button(ctrl_frame, text="Reset", command=self.reset).pack(pady=3, fill=tk.X)
        ttk.Button(ctrl_frame, text="Próximo Ciclo", command=self.next_cycle).pack(pady=3, fill=tk.X)

        tk.Label(ctrl_frame, text="Pausa (ms):", bg="#1e1e1e",
                 fg="#ffffff").pack(pady=2)
        self.delay_var = tk.IntVar(value=500)
        ttk.Scale(ctrl_frame, from_=100, to=3000,
                  variable=self.delay_var).pack(fill=tk.X, padx=5)
        ttk.Entry(ctrl_frame, textvariable=self.delay_var,
                  width=6).pack()

    def define_examples(self):
        self.examples = {
            1: """
            ; === Exemplo 1: Soma 5 + 3 ===
            LOCO 5      ; Carrega 5 no AC
            STOD VAL1   ; Armazena 5 na variavel VAL1
            LOCO 3      ; Carrega 3 no AC
            ADDD VAL1   ; Soma AC = AC + VAL1 (3 + 5)
            STOD RES    ; Armazena 8 na variavel RES
            JUMP 0      ; Pausa (Loop infinito no endereço 0)

            VAL1: 0     ; Espaco para variavel
            RES: 0      ; Espaco para resultado
            """,
            2: """
            ; === Exemplo 2: Multiplicacao (5 * 4) ===
            ; O MIC-1 nao tem instrucao MULT.
            ; Fazemos um loop somando 5, 4 vezes.
            
            LOCO 5      ; Valor A
            STOD A
            LOCO 4      ; Valor B (contador)
            STOD B
            LOCO 0
            STOD RES    ; Zera o resultado

            LOOP:
            LODD B      ; Carrega contador
            JZER FIM    ; Se B=0, acabou
            SUBD CONST1 ; Decrementa B (B = B - 1)
            STOD B
            
            LODD RES    ; Carrega acumulado parcial
            ADDD A      ; Soma A
            STOD RES    ; Salva
            JUMP LOOP   ; Repete

            FIM:
            LODD RES    ; Resultado final no AC (20)
            JUMP 0

            A: 0
            B: 0
            RES: 0
            CONST1: 1   ; Constante para subtracao
            """,
            3: """
            ; === Exemplo 3: Soma Recursiva (1 a 5) ===
            ; Calcula 5 + 4 + 3 + 2 + 1 = 15
            ; Demonstra uso de CALL, PUSH, POP, RETN
            
            LOCO 5      ; N = 5
            PUSH        ; Empilha argumento
            CALL SUM    ; Chama funcao recursiva
            POP         ; Limpa argumento da pilha
            STOD TOTAL  ; Salva resultado
            JUMP 0

            SUM:
            LODL 1      ; Carrega N da pilha (SP + 1)
            JZER BASE   ; Se N=0, caso base

            ; Passo recursivo: return N + sum(N-1)
            LODL 1      ; Carrega N
            SUBD CONST1 ; N - 1
            PUSH        ; Empilha N-1
            CALL SUM    ; Chama sum(N-1)
            POP         ; Desempilha argumento
            
            ; AC contem sum(N-1). Somar N agora.
            ADDL 1      ; AC = AC + (valor em SP+1, que é N)
            RETN

            BASE:
            LOCO 0      ; Retorna 0
            RETN

            CONST1: 1
            TOTAL: 0
            """
        }

    def load_and_compile_example(self, n):
        code = self.examples[n]
        self.asm_text.delete(1.0, tk.END)
        self.asm_text.insert(tk.END, code.strip())
        self.assemble()
        self.load_to_memory()
        message = f"Exemplo {n} carregado e montado!"
        messagebox.showinfo("Pronto!", message)

    def assemble(self):
        code = self.asm_text.get(1.0, tk.END).strip().split('\n')
        machine_code = []
        labels = {}
        addr = 0

    
        for line in code:
            line = line.split(';')[0].strip()
            if ':' in line:
                label, _ = line.split(':', 1)
                labels[label.strip()] = addr
                if len(line.split(':', 1)[1].strip()) > 0:
                    addr += 1
            elif line and not line.startswith(';'):
                addr += 1

        addr = 0
        self.hex_text.config(state=tk.NORMAL)
        self.hex_text.delete(1.0, tk.END)

        for line in code:
            line = line.split(';')[0].strip()
            if ':' in line:
                line = line.split(':', 1)[1].strip()
            if not line:
                continue

            parts = line.split()
            if not parts:
                continue

            mnemonic = parts[0].upper()
            arg = parts[1] if len(parts) > 1 else None

            instr = 0
            if mnemonic in ["LODD", "STOD", "ADDD", "SUBD", "JPOS", "JZER",
                            "JUMP", "LODL", "STOL", "ADDL", "SUBL",
                            "JNEG", "JNZE", "CALL"]:
                if arg and arg in labels:
                    arg_val = labels[arg]
                else:
                    arg_val = int(arg) if arg and arg.lstrip('-').isdigit() else 0
                
                opcode = {
                    "LODD": 0x0, "STOD": 0x1, "ADDD": 0x2, "SUBD": 0x3,
                    "JPOS": 0x4, "JZER": 0x5, "JUMP": 0x6, 
                    "LODL": 0x8, "STOL": 0x9, "ADDL": 0xA, "SUBL": 0xB,
                    "JNEG": 0xC, "JNZE": 0xD, "CALL": 0xE
                }[mnemonic]
                instr = (opcode << 12) | (arg_val & 0xFFF)

            elif mnemonic == "LOCO":
                arg_val = int(arg) if arg and arg.lstrip('-').isdigit() else 0
                instr = (0x7 << 12) | (arg_val & 0x0FF)
            elif mnemonic == "PSHI": instr = 0xF000
            elif mnemonic == "POPI": instr = 0xF200
            elif mnemonic == "PUSH": instr = 0xF400
            elif mnemonic == "POP":  instr = 0xF600
            elif mnemonic == "RETN": instr = 0xF800
            elif mnemonic == "SWAP": instr = 0xFA00
            elif mnemonic == "INSP":
                y = int(arg) & 0xFF
                instr = 0xFC00 | y
            elif mnemonic == "DESP":
                y = int(arg) & 0xFF
                instr = 0xFE00 | y
            else:
                if mnemonic.isdigit():
                    instr = int(mnemonic)
                else:
                    instr = 0

            machine_code.append(instr)
            self.hex_text.insert(tk.END, f"{addr:3}: {instr:04X}\n")
            addr += 1

        self.hex_text.config(state=tk.DISABLED)
        self.compiled_code = machine_code

    def load_to_memory(self):
        if not self.compiled_code:
            messagebox.showwarning("Erro", "Monte o programa primeiro!")
            return
        # Limpa memória antes de carregar
        self.memory = [0] * 4096
        for i, instr in enumerate(self.compiled_code):
            self.memory[i] = instr
        self.update_memory_view()
        self.reset()


    def update_memory_view(self):
        for item in self.mem_tree.get_children():
            self.mem_tree.delete(item)
        # Mostra as primeiras 40 posições para ver código e variáveis
        for i in range(40):
            val = self.memory[i]
            bin_val = format((val + 2**16) % 2**16, '016b')
            self.mem_tree.insert('', tk.END,
                                 values=(f"{i}", bin_val, f"{val}", f"{val:04X}"))

    def update_registers(self):
        """Show all registers in 16-bit binary (PC/SP/MAR are 12-bit -> zero-filled)"""
        for reg, var in self.reg_vars.items():
            val = getattr(self, reg)
            if reg in ["PC", "SP", "MAR"]:
                bin_val = format(val & 0xFFF, '016b')
            else:
                bin_val = format(val & 0xFFFF, '016b')
            var.set(bin_val)

    def log_micro(self, line):
        self.hist_text.config(state=tk.NORMAL)
        self.hist_text.insert(tk.END, line + "\n")
        self.hist_text.see(tk.END)
        self.hist_text.config(state=tk.DISABLED)

    def lshift(self, val):
        return (val << 1) & 0xFFFF

    def get_value(self, name):
        if name == "pc": return self.PC
        elif name == "ac": return self.AC
        elif name == "sp": return self.SP
        elif name == "ir": return self.IR
        elif name == "mbr": return self.MBR
        elif name == "amask": return self.amask
        elif name == "smask": return self.smask
        elif name.isdigit(): return int(name)
        else: return getattr(self, name.upper(), 0)

    def set_value(self, name, val):
        name = name.upper()
        if name == "PC": self.PC = val & 0xFFF
        elif name == "AC": self.AC = val & 0xFFFF
        elif name == "SP": self.SP = val & 0xFFF
        elif name == "IR": self.IR = val & 0xFFFF
        elif name == "TIR": self.TIR = val & 0xFFFF
        elif name == "MAR": self.MAR = val & 0xFFF
        elif name == "MBR": self.MBR = val & 0xFFFF
        elif name in ["A","B","C","D","E","F"]:
            setattr(self, name, val & 0xFFFF)
        
    def execute_micro(self, addr):
        if addr >= len(self.microprogram) or not self.microprogram[addr]:
            return False

        action, next_addr, cond = self.microprogram[addr]
        self.log_micro(f"{addr:3}: {action}")

        for stmt in [s.strip() for s in action.split(';') if s.strip()]:
            if ':=' in stmt:
                left, right = stmt.split(':=')
                left = left.strip()
                right = right.strip()
                val = 0 

                if '+' in right and not any(x in right for x in ['lshift','band','inv']):
                    ops = right.split('+')
                    a = self.get_value(ops[0].strip())
                    b = self.get_value(ops[1].strip())
                    val = (a + b) & 0xFFFF
                elif 'inv' in right:
                    b = self.get_value(right.split('(')[1].split(')')[0])
                    val = (~b) & 0xFFFF
                elif 'band' in right:
                    args = right[5:-1].split(',')
                    a = self.get_value(args[0].strip())
                    b = self.get_value(args[1].strip())
                    val = a & b
                elif 'lshift' in right:
                    arg = right.split('(')[1].split(')')[0]
                    if '+' in arg:
                        ops = arg.split('+')
                        a = self.get_value(ops[0].strip())
                        b = self.get_value(ops[1].strip())
                        val = self.lshift((a + b) & 0xFFFF)
                    else:
                        val = self.lshift(self.get_value(arg))
                else:
                    val = self.get_value(right)

                if left.lower() in ["ac", "tir", "alu"]:
                    self.N = (val & 0x8000) != 0
                    self.Z = (val & 0xFFFF) == 0

                self.set_value(left, val)

            elif stmt == "rd":
                self.MBR = self.memory[self.MAR]
            elif stmt == "wr":
                self.memory[self.MAR] = self.MBR

        if cond == "n" and self.N: return next_addr
        if cond == "z" and self.Z: return next_addr
        if cond is None: return next_addr
        if cond: 
            return addr + 1
        
        return next_addr 

    def reset(self):
        self.PC = 0
        self.AC = 0
        self.SP = 4095
        self.IR = self.TIR = self.MAR = self.MBR = 0
        self.A = self.B = self.C = self.D = self.E = self.F = 0
        self.N = self.Z = False
        self.current_micro_addr = 0
        self.hist_text.config(state=tk.NORMAL)
        self.hist_text.delete(1.0, tk.END)
        self.hist_text.config(state=tk.DISABLED)
        self.update_registers()
        self.update_memory_view()

    def step(self):
        self.running = False
        self.execute_one_micro()

    def next_cycle(self):
        self.running = False
        if self.current_micro_addr != 0 and self.PC == 0:
            self.reset() 
            return

        start_pc = self.PC
        while self.running is False:
            if not self.execute_one_micro():
                break
            if self.current_micro_addr == 0 and self.PC != start_pc:
                break
            if self.current_micro_addr == 0 and self.PC == start_pc and start_pc == 0:
                 break


    def execute_one_micro(self):
        #começa nova instrução
        if self.current_micro_addr == 0:
            if self.PC >= len(self.memory) or (self.memory[self.PC] == 0 and self.PC > 0):
                messagebox.showinfo("Fim", "Programa concluído (PC aponta para 0 ou fora dos limites).")
                self.running = False
                return False
            self.log_micro(f"---- INSTRUÇÃO (PC={self.PC}, IR={self.memory[self.PC]:04X}) ----")

        next_addr = self.execute_micro(self.current_micro_addr)
        if next_addr is False:
            messagebox.showerror("Erro", f"Microinstrução inválida em {self.current_micro_addr}")
            self.running = False
            return False

        self.current_micro_addr = next_addr

        self.update_registers()
        self.update_memory_view()
        return True

    def run(self):
        self.running = True
        self.root.after(0, self.run_loop)

    def run_loop(self):
        if not self.running:
            return
        if self.execute_one_micro():
            self.root.after(self.delay_var.get(), self.run_loop)
        else:
            self.running = False

if __name__ == "__main__":
    root = tk.Tk()
    app = MIC1Simulator(root)
    root.mainloop()